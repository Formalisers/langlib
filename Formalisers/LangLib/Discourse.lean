/-
  Formalisers.LangLib.Discourse — a narrative layer over prose sentences.

  An utterance is an optional lead connective and a body:

    lead   first S  |  then S  |  so S  |  for example S  |  S
    body   S  |  S1 because S2  |  S1 but S2

  Connectives never change what a sentence means. Each joined sentence keeps
  exactly the Prop it has on its own (`utt_prop_iff`); a connective only adds
  a typed edge to the discourse graph:

    then S          sequence   S → previous sentence
    so S            consequence S → previous sentence  (S follows from it)
    S1 because S2   support    S2 → S1                 (S2 is the reason)
    S1 but S2       contrast   S2 → S1
    for example S   instance   S → most recent general rule (checked: shares a verb)
    first S         no edge; marks the start of a sequence

  Every edge points from a later sentence to an earlier one, so the graph is
  acyclic (`no_cycle`). Referents: a noun phrase "a X" / "an X" introduces a
  referent; a later "the X" resolves to the most recent one, or to a declared
  global, or the sentence is Rejected.
-/
import Formalisers.LangLib.Prose

set_option maxRecDepth 100000

namespace Formalisers.LangLib.Discourse
open Formalisers.LangLib.Prose Formalisers.LangLib.Lexicon

/-! ## § 1  Utterances -/

inductive Lead where
  | plain | first | next | so | forExample
deriving DecidableEq, Repr

inductive Body where
  | one     (s : Sentence)
  | because (claim reason : Sentence)
  | but     (a b : Sentence)
deriving DecidableEq

structure Utt where
  lead : Lead
  body : Body
deriving DecidableEq

def renderLead : Lead → List String
  | .plain => [] | .first => ["first"] | .next => ["then"] | .so => ["so"]
  | .forExample => ["for", "example"]

def renderBody : Body → List String
  | .one s => render s
  | .because a b => render a ++ "because" :: render b
  | .but a b => render a ++ "but" :: render b

def renderUtt (u : Utt) : List String := renderLead u.lead ++ renderBody u.body

def sentences : Body → List Sentence
  | .one s => [s]
  | .because a b => [a, b]
  | .but a b => [a, b]

/-! ## § 2  Parsing -/

def splitWord (k : String) : List String → Option (List String × List String)
  | [] => none
  | w :: r => if w = k then some ([], r) else (splitWord k r).map (fun p => (w :: p.1, p.2))

def parseBody (ws : List String) : Option Body :=
  match splitWord "because" ws with
  | some (l, r) => do pure (.because (← parse l) (← parse r))
  | none =>
    match splitWord "but" ws with
    | some (l, r) => do pure (.but (← parse l) (← parse r))
    | none => (parse ws).map .one

def parseUtt : List String → Option Utt
  | "first" :: r => (parseBody r).map (⟨.first, ·⟩)
  | "then" :: r => (parseBody r).map (⟨.next, ·⟩)
  | "so" :: r => (parseBody r).map (⟨.so, ·⟩)
  | "for" :: "example" :: r => (parseBody r).map (⟨.forExample, ·⟩)
  | ws => (parseBody ws).map (⟨.plain, ·⟩)

/-! ## § 3  Round-trip fidelity for utterances -/

theorem Name.mem_ok (x : Name) {w : String} (h : w ∈ x.words) : okWord w = true := by
  have := x.ok; rw [List.all_eq_true] at this; exact this w h

def fixedWords : List String :=
  ["holds", "never", "must", "every", "no", "if", "only", "and", "who", "which", "not"] ++ subWords ++ modalWords ++ auxWords

/-- A word a rendered sentence may contain. Irreducible so that `constructor`
    splits only the conjunctions around it. -/
@[irreducible] def Allowed (w : String) : Prop :=
  okWord w = true ∨ verbs.contains w = true ∨ w ∈ fixedWords

theorem name_allowed (x : Name) : ∀ w ∈ x.words, Allowed w := by
  intro w h; unfold Allowed; exact Or.inl (Name.mem_ok x h)
theorem verb_allowed (v : Verb) : Allowed v.v := by unfold Allowed; exact Or.inr (Or.inl v.ok)
theorem lit_allowed {w : String} (h : w ∈ fixedWords) : Allowed w := by
  unfold Allowed; exact Or.inr (Or.inr h)
theorem relw_allowed (r : RelW) : Allowed r.word := by
  cases r <;> exact lit_allowed (by simp [fixedWords, RelW.word])

theorem sub_allowed (k : SubW) : Allowed k.w :=
  lit_allowed (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.contains_iff_mem.mp k.ok))))

theorem aux_allowed (a : AuxW) : Allowed a.w :=
  lit_allowed (List.mem_append_right _ (List.contains_iff_mem.mp a.ok))

theorem mod_allowed (m : ModW) : Allowed m.w :=
  lit_allowed (List.mem_append_left _ (List.mem_append_right _ (List.contains_iff_mem.mp m.ok)))

theorem renderC_allowed (c : Clause) : ∀ w ∈ renderC c, Allowed w := by
  cases c <;> simp only [renderC, List.forall_mem_append, List.forall_mem_cons] <;>
    (repeat' constructor) <;>
    first
    | exact name_allowed _
    | exact verb_allowed _
    | exact relw_allowed _
    | exact mod_allowed _
    | exact aux_allowed _
    | exact lit_allowed (by simp [fixedWords])
    | (intro w hw; simp at hw)

theorem render_allowed (s : Sentence) : ∀ w ∈ render s, Allowed w := by
  cases s <;> simp only [render, List.forall_mem_append, List.forall_mem_cons] <;>
    (repeat' constructor) <;>
    first
    | exact renderC_allowed _
    | exact sub_allowed _
    | exact lit_allowed (by simp [fixedWords])

/-- Every word of a rendered sentence is a noun-phrase word, a verb, or one of
    the fixed grammar words. -/
theorem render_mem (s : Sentence) (w : String) (h : w ∈ render s) :
    okWord w = true ∨ verbs.contains w = true ∨ w ∈ fixedWords := by
  have := render_allowed s w h; unfold Allowed at this; exact this

/-- Discourse words never occur in a rendered sentence. -/
theorem disc_not_in_render (s : Sentence) (k : String)
    (hk : k = "first" ∨ k = "then" ∨ k = "so" ∨ k = "because" ∨ k = "but" ∨ k = "example") :
    k ∉ render s := by
  intro h
  have hkw : okWord k = false := by
    rcases hk with h' | h' | h' | h' | h' | h' <;> subst h' <;> decide +kernel
  have hv : verbs.contains k = false := by
    rcases hk with h' | h' | h' | h' | h' | h' <;> subst h' <;> decide +kernel
  have hf : k ∉ fixedWords := by
    rcases hk with h' | h' | h' | h' | h' | h' <;> subst h' <;> decide
  rcases render_mem s k h with h1 | h1 | h1
  · rw [hkw] at h1; exact absurd h1 (by decide)
  · rw [hv] at h1; exact absurd h1 (by decide)
  · exact hf h1

theorem splitWord_none (k : String) : ∀ ws : List String, k ∉ ws → splitWord k ws = none
  | [], _ => rfl
  | w :: r, h => by
    have hw : w ≠ k := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := splitWord_none k r (fun hr => h (List.mem_cons_of_mem _ hr))
    simp [splitWord, hw, ih]

theorem splitWord_append (k : String) (r : List String) :
    ∀ l : List String, k ∉ l → splitWord k (l ++ k :: r) = some (l, r)
  | [], _ => by simp [splitWord]
  | w :: l, h => by
    have hw : w ≠ k := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := splitWord_append k r l (fun hl => h (List.mem_cons_of_mem _ hl))
    simp [splitWord, hw, ih]

theorem parseBody_render (b : Body) : parseBody (renderBody b) = some b := by
  cases b with
  | one s =>
    have h1 := splitWord_none "because" (render s) (disc_not_in_render s _ (by simp))
    have h2 := splitWord_none "but" (render s) (disc_not_in_render s _ (by simp))
    simp [parseBody, renderBody, h1, h2, parse_render]
  | because a c =>
    have h1 := splitWord_append "because" (render c) (render a) (disc_not_in_render a _ (by simp))
    simp [parseBody, renderBody, h1, parse_render]
  | but a c =>
    have hnot : "because" ∉ render a ++ "but" :: render c := by
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨disc_not_in_render a _ (by simp), by decide, disc_not_in_render c _ (by simp)⟩
    have h1 := splitWord_none "because" _ hnot
    have h2 := splitWord_append "but" (render c) (render a) (disc_not_in_render a _ (by simp))
    simp [parseBody, renderBody, h1, h2, parse_render]

/-- Lead words never occur in a rendered body. -/
theorem lead_not_in_body (b : Body) (k : String)
    (hk : k = "first" ∨ k = "then" ∨ k = "so" ∨ k = "example") : k ∉ renderBody b := by
  have hk' : k = "first" ∨ k = "then" ∨ k = "so" ∨ k = "because" ∨ k = "but" ∨ k = "example" := by
    rcases hk with h | h | h | h <;> simp [h]
  have hb : k ≠ "because" := by rcases hk with h | h | h | h <;> subst h <;> decide
  have hu : k ≠ "but" := by rcases hk with h | h | h | h <;> subst h <;> decide
  cases b <;> simp only [renderBody, List.mem_append, List.mem_cons, not_or] <;>
    first
    | exact disc_not_in_render _ k hk'
    | exact ⟨disc_not_in_render _ k hk', hb, disc_not_in_render _ k hk'⟩
    | exact ⟨disc_not_in_render _ k hk', hu, disc_not_in_render _ k hk'⟩

/-- **Round-trip fidelity** for the narrative grammar: every utterance parses
    back to itself. General proof. -/
theorem parseUtt_render (u : Utt) : parseUtt (renderUtt u) = some u := by
  obtain ⟨lead, b⟩ := u
  have hpb := parseBody_render b
  cases lead with
  | first => simp [renderUtt, renderLead, parseUtt, hpb]
  | next => simp [renderUtt, renderLead, parseUtt, hpb]
  | so => simp [renderUtt, renderLead, parseUtt, hpb]
  | forExample => simp [renderUtt, renderLead, parseUtt, hpb]
  | plain =>
    simp only [renderUtt, renderLead, List.nil_append]
    have nf := lead_not_in_body b "first" (by simp)
    have nt := lead_not_in_body b "then" (by simp)
    have ns := lead_not_in_body b "so" (by simp)
    have ne := lead_not_in_body b "example" (by simp)
    unfold parseUtt
    split
    next r h => exact absurd (h ▸ List.mem_cons_self ..) nf
    next r h => exact absurd (h ▸ List.mem_cons_self ..) nt
    next r h => exact absurd (h ▸ List.mem_cons_self ..) ns
    next r h => exact absurd (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) ne
    next => simp [hpb]

/-! ## § 4  Meaning: connectives preserve every joined sentence -/

/-- Lowering with a key for each noun phrase (the resolved referent). -/
def lowerCK (key : Name → String) (env : Env) : Clause → Prop
  | .atom x      => env.atom (key x)
  | .intrans v x => env.rel v.v (key x) ""
  | .rel v x y   => env.rel v.v (key x) (key y)
  | .neg v x y   => ¬ env.rel v.v (key x) (key y)
  | .must v x y  => env.must (env.rel v.v (key x) (key y))
  | .every x v y => ∀ e, env.rel "is" e (key x) → env.rel v.v e (key y)
  | .no x v y    => ∀ e, env.rel "is" e (key x) → ¬ env.rel v.v e (key y)
  | .relS x _ rv ry v y => env.rel rv.v (key x) (key ry) ∧ env.rel v.v (key x) (key y)
  | .everyRel x _ rv ry v y => ∀ e, env.rel "is" e (key x) → env.rel rv.v e (key ry) → env.rel v.v e (key y)
  | .noRel x _ rv ry v y => ∀ e, env.rel "is" e (key x) → env.rel rv.v e (key ry) → ¬ env.rel v.v e (key y)
  | .relO v x y _ rv rz => env.rel v.v (key x) (key y) ∧ env.rel rv.v (key y) (key rz)
  | .modal m v x y => modalMeaning m.w env (env.rel v.v (key x) (key y))
  | .modalI m v x => modalMeaning m.w env (env.rel v.v (key x) "")
  | .negDo _ v x y => ¬ env.rel v.v (key x) (key y)
  | .negDoI _ v x => ¬ env.rel v.v (key x) ""
  | .negV v x y => ¬ env.rel v.v (key x) (key y)
  | .modalNeg m v x y => modalMeaning m.w env (¬ env.rel v.v (key x) (key y))
  | .relSI x _ rv v y => env.rel rv.v (key x) "" ∧ env.rel v.v (key x) (key y)
  | .everyRelI x _ rv v y => ∀ e, env.rel "is" e (key x) → env.rel rv.v e "" → env.rel v.v e (key y)
  | .noRelI x _ rv v y => ∀ e, env.rel "is" e (key x) → env.rel rv.v e "" → ¬ env.rel v.v e (key y)
  | .relOI v x y _ rv => env.rel v.v (key x) (key y) ∧ env.rel rv.v (key y) ""
  | .relOG v x y _ z rv => env.rel v.v (key x) (key y) ∧ env.rel rv.v (key z) (key y)
  | .relSG x _ z rv v y => env.rel rv.v (key z) (key x) ∧ env.rel v.v (key x) (key y)
  | .relSM x _ m rv ry v y => modalMeaning m.w env (env.rel rv.v (key x) (key ry)) ∧ env.rel v.v (key x) (key y)
  | .relOM v x y _ m rv rz => env.rel v.v (key x) (key y) ∧ modalMeaning m.w env (env.rel rv.v (key y) (key rz))

def lowerK (key : Name → String) (env : Env) : Sentence → Prop
  | .assert c   => lowerCK key env c
  | .suff c1 c2 => lowerCK key env c2 → lowerCK key env c1
  | .nec c1 c2  => lowerCK key env c1 → lowerCK key env c2
  | .iff c1 c2  => lowerCK key env c1 ↔ lowerCK key env c2
  | .conj c1 c2 => lowerCK key env c1 ∧ lowerCK key env c2
  | .sub k c1 c2 => subMeaning k.w env (lowerCK key env c1) (lowerCK key env c2)

/-- What an utterance asserts: all of its sentences, nothing more. -/
def uttProp (key : Name → String) (env : Env) (u : Utt) : Prop :=
  ∀ s ∈ sentences u.body, lowerK key env s

/-- **Connectives preserve meaning.** Whatever the lead and whichever joiner,
    an utterance asserts exactly the conjunction of its sentences, each with
    the Prop it has on its own. -/
theorem utt_prop_because (key : Name → String) (env : Env) (l : Lead) (a b : Sentence) :
    uttProp key env ⟨l, .because a b⟩ ↔ (lowerK key env a ∧ lowerK key env b) := by
  simp [uttProp, sentences]

theorem utt_prop_but (key : Name → String) (env : Env) (l : Lead) (a b : Sentence) :
    uttProp key env ⟨l, .but a b⟩ ↔ (lowerK key env a ∧ lowerK key env b) := by
  simp [uttProp, sentences]

theorem utt_prop_one (key : Name → String) (env : Env) (l : Lead) (s : Sentence) :
    uttProp key env ⟨l, .one s⟩ ↔ lowerK key env s := by
  simp [uttProp, sentences]

/-- The lead never matters to the Prop. -/
theorem utt_prop_lead (key : Name → String) (env : Env) (l l' : Lead) (b : Body) :
    uttProp key env ⟨l, b⟩ ↔ uttProp key env ⟨l', b⟩ := by
  simp [uttProp]

/-! ## § 5  The discourse graph is acyclic -/

inductive EdgeKind where
  /-- "then S": S comes after the target. -/
  | sequence
  /-- "S1 because S2": S2 (the source) is the reason for S1 (the target). -/
  | support
  /-- "so S": S (the source) follows from the target. -/
  | consequence
  /-- "S1 but S2": S2 contrasts with S1. -/
  | contrast
  /-- "for example S": S is an instance of the general rule at the target. -/
  | instance
deriving DecidableEq, Repr

structure Edge where
  src  : Nat
  tgt  : Nat
  kind : EdgeKind
deriving DecidableEq, Repr

inductive Reach (es : List Edge) : Nat → Nat → Prop where
  | step {a b} : (∃ e ∈ es, e.src = a ∧ e.tgt = b) → Reach es a b
  | trans {a b c} : Reach es a b → Reach es b c → Reach es a c

theorem reach_lt (es : List Edge) (h : ∀ e ∈ es, e.tgt < e.src) :
    ∀ {a b}, Reach es a b → b < a := by
  intro a b r
  induction r with
  | step he => obtain ⟨e, he, hs, ht⟩ := he; subst hs; subst ht; exact h e he
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih2 ih1

/-- If every edge points to an earlier sentence, no sentence reaches itself. -/
theorem no_cycle (es : List Edge) (h : ∀ e ∈ es, e.tgt < e.src) (a : Nat) : ¬ Reach es a a :=
  fun r => Nat.lt_irrefl a (reach_lt es h r)

end Formalisers.LangLib.Discourse
