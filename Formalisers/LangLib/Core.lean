/-
  Formalisers.LangLib.Core — the first slice of Lean-ready English.

  Four constructions, each with ONE declared meaning:

    SufficientCondition    "Q holds if C holds."            C → Q
    NecessaryCondition     "Q holds only if C holds."       Q → C
    NecessaryAndSufficient "Q holds if and only if C holds." Q ↔ C
    Permission             "A may grant S if C holds."      C → Permitted A S

  The fifth construction, Never ("X never holds."  ¬ X), was added
  the same day because negation blocks the most real acceptance criteria.

  The pipeline is   tokens --parse--> IR --lower--> Prop,   and
  IR --render--> tokens gives canonical English. Anything outside the
  fragment is Rejected with a diagnostic; nothing is guessed.
-/
import Formalisers.LeanLex

namespace Formalisers.LangLib

/-! ## § 1  Identifiers: names that cannot collide with the grammar. -/

/-- Words the grammar itself uses. An identifier may not be one of them,
    which is what makes parsing deterministic. -/
def keywords : List String := ["holds", "if", "only", "and", "may", "grant", "never", "no"]

/-- Words with no definition in this environment. They are rejected with a
    named reason instead of being given a plausible meaning. -/
def undefinedWords : List String :=
  ["unless", "promptly", "reasonable", "reasonably", "soon", "appropriate", "not"]

def validIdent (s : String) : Bool :=
  !(s == "") && !(keywords.contains s) && !(undefinedWords.contains s)
    && !(s.toList.contains ' ')

/-- A name for a condition, an actor or a subject. Carries its own proof of
    validity, so every IR value is renderable and re-parseable. -/
structure Ident where
  name : String
  ok   : validIdent name = true

theorem Ident.ne_never (i : Ident) : i.name ≠ "never" := by
  intro h; have := i.ok; rw [h] at this; exact absurd this (by decide)

theorem Ident.ext' {a b : Ident} (h : a.name = b.name) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

/-! ## § 2  The semantic IR. -/

/-- The authoritative representation of what a sentence means. -/
inductive IR where
  /-- `cond` is enough for `concl`. -/
  | sufficientCondition    (cond concl : Ident)
  /-- `concl` cannot hold without `cond`. -/
  | necessaryCondition     (cond concl : Ident)
  /-- Both directions. -/
  | necessaryAndSufficient (cond concl : Ident)
  /-- A deontic permission, not a statement about who qualifies. -/
  | permission             (authority subject cond : Ident)
  /-- A prohibition or invariant: `x` holds in no world the rule admits.
      Canonical "X never holds."; "No X holds." is accepted as a second
      wording of the same meaning. -/
  | never                  (x : Ident)

/-- Reuse of LeanLex's definition grades: a rule's strength and a word's
    definitional strength are the same three-way distinction. Permission is
    deontic, so it has no grade in that lattice. -/
def IR.defKind : IR → Option Formalisers.LeanLex.DefKind
  | .sufficientCondition .. => some .sufficient
  | .necessaryCondition .. => some .necessary
  | .necessaryAndSufficient .. => some .iff
  | .permission .. => none
  | .never .. => none

/-! ## § 3  Canonical English (render). -/

def render : IR → List String
  | .sufficientCondition c q => [q.name, "holds", "if", c.name, "holds"]
  | .necessaryCondition c q => [q.name, "holds", "only", "if", c.name, "holds"]
  | .necessaryAndSufficient c q =>
      [q.name, "holds", "if", "and", "only", "if", c.name, "holds"]
  | .permission a s c => [a.name, "may", "grant", s.name, "if", c.name, "holds"]
  | .never x => [x.name, "never", "holds"]

def renderString (a : IR) : String := String.intercalate " " (render a) ++ "."

/-! ## § 4  Deterministic parser with diagnostics. -/

inductive Parsed where
  | ok       (a : IR)
  | rejected (diagnostic : String)

/-- A one-word summary of a parse, so verdicts can be checked by `decide`. -/
def Parsed.kind : Parsed → String
  | .ok (.sufficientCondition ..) => "sufficient"
  | .ok (.necessaryCondition ..) => "necessary"
  | .ok (.necessaryAndSufficient ..) => "iff"
  | .ok (.permission ..) => "permission"
  | .ok (.never ..) => "never"
  | .rejected _ => "rejected"

def mkIdent (s : String) : Except String Ident :=
  if h : validIdent s = true then .ok ⟨s, h⟩
  else if undefinedWords.contains s then
    .error s!"'{s}' has no definition in this environment"
  else .error s!"'{s}' is not a valid name (empty, spaced or a grammar word)"

def diagnose (ts : List String) : String :=
  match ts.find? (undefinedWords.contains ·) with
  | some w => s!"'{w}' has no definition in this environment; state the condition with if, only if, or if and only if"
  | none => "unsupported construction: the sentence matches none of the declared patterns"

def parse (ts : List String) : Parsed :=
  let build (f : Ident → Ident → IR) (c q : String) : Parsed :=
    match mkIdent c, mkIdent q with
    | .ok c', .ok q' => .ok (f c' q')
    | .error e, _ => .rejected e
    | _, .error e => .rejected e
  match ts with
  | [q, "holds", "if", "and", "only", "if", c, "holds"] => build .necessaryAndSufficient c q
  | [q, "holds", "only", "if", c, "holds"] => build .necessaryCondition c q
  | [q, "holds", "if", c, "holds"] => build .sufficientCondition c q
  | [a, "may", "grant", s, "if", c, "holds"] =>
      match mkIdent a, mkIdent s, mkIdent c with
      | .ok a', .ok s', .ok c' => .ok (.permission a' s' c')
      | .error e, _, _ => .rejected e
      | _, .error e, _ => .rejected e
      | _, _, .error e => .rejected e
  | [x, "never", "holds"] =>
      match mkIdent x with
      | .ok x' => .ok (.never x')
      | .error e => .rejected e
  | ["no", x, "holds"] =>
      match mkIdent x with
      | .ok x' => .ok (.never x')
      | .error e => .rejected e
  | _ => .rejected (diagnose ts)

/-- Split a sentence into tokens (spaces), dropping one trailing full stop. -/
def tokenize (s : String) : List String :=
  let s := if s.endsWith "." then String.ofList s.toList.dropLast else s
  (s.splitOn " ").filter (!·.isEmpty)

def parseString (s : String) : Parsed := parse (tokenize s)

/-! ## § 5  Lowering to Lean propositions. -/

/-- What the names mean: which conditions hold, and who is permitted to
    grant what. Permission is its own predicate, deliberately separate from
    `holds`. -/
structure Env where
  holds     : String → Prop
  permitted : String → String → Prop

def lower (env : Env) : IR → Prop
  | .sufficientCondition c q => env.holds c.name → env.holds q.name
  | .necessaryCondition c q => env.holds q.name → env.holds c.name
  | .necessaryAndSufficient c q => env.holds q.name ↔ env.holds c.name
  | .permission a s c => env.holds c.name → env.permitted a.name s.name
  | .never x => ¬ env.holds x.name

/-! ## § 6  Theorems. -/

theorem mkIdent_of_ok (i : Ident) : mkIdent i.name = .ok i := by
  unfold mkIdent; rw [dif_pos i.ok]

/-- **Round-trip fidelity**, for every IR value: rendering then parsing gives
    back the same meaning. General proof, no enumeration. -/
theorem parse_render (a : IR) : parse (render a) = .ok a := by
  cases a <;> simp [render, parse, mkIdent_of_ok]

/-- Necessary and sufficient together are exactly the biconditional. -/
theorem nec_and_suff_iff (env : Env) (c q : Ident) :
    (lower env (.necessaryCondition c q) ∧ lower env (.sufficientCondition c q))
      ↔ lower env (.necessaryAndSufficient c q) := by
  simp only [lower]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- A sufficient condition and a necessary condition are different rules:
    whenever the two names differ there is a world where one holds and the
    other fails. -/
theorem suff_ne_nec (c q : Ident) (hcq : c.name ≠ q.name) :
    ∃ env : Env, lower env (.necessaryCondition c q)
      ∧ ¬ lower env (.sufficientCondition c q) := by
  refine ⟨⟨fun s => s = c.name, fun _ _ => True⟩, ?_, ?_⟩
  · intro _; rfl
  · intro h; exact hcq (h rfl).symm

/-- Permission is not qualification: "A may grant S if C" does not make S
    hold, even when C holds. -/
theorem permission_ne_holds (a s c : Ident) (hcs : c.name ≠ s.name) :
    ∃ env : Env, lower env (.permission a s c) ∧ env.holds c.name ∧ ¬ env.holds s.name := by
  refine ⟨⟨fun x => x = c.name, fun _ _ => True⟩, fun _ => trivial, rfl, ?_⟩
  intro h; exact hcs h.symm

/-- Two wordings, one meaning: "No X holds." parses to the same IR as the
    canonical "X never holds." -/
theorem no_form_eq_never_form (x : Ident) :
    parse ["no", x.name, "holds"] = parse [x.name, "never", "holds"] := by
  have h := x.ne_never
  simp [parse, mkIdent_of_ok, h]

/-- A prohibition defeats any sufficient condition for the prohibited thing:
    if X never holds and C is enough for X, then C never holds either. -/
theorem never_blocks_sufficient (env : Env) (c x : Ident)
    (hn : lower env (.never x)) (hs : lower env (.sufficientCondition c x)) :
    ¬ env.holds c.name :=
  fun hc => hn (hs hc)

end Formalisers.LangLib
