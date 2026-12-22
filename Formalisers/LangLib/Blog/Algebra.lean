/-
  Formalisers.LangLib.Blog.Algebra — summarising by algebraic manipulation.

  The task: translate every essay of a published series into Lean-ready
  English, then compose the summary by algebraic manipulation up to the
  highest-level summaries.

  A summary step here is a rule applied to parsed sentences (IR values), never
  to strings. Each rule is checked (`apply` is a total function on the IR) and
  proved sound: in every world where the premises hold, so does the conclusion
  (`apply_sound`). A derivation is a list of steps over a sentence database;
  `chainOk_sound` lifts soundness to the whole derivation, so a top-level
  summary sentence is entailed by the essay sentences it was derived from.

  Rules (the combination rules of the brief):
    chainSuff   C1 if C2 ,  C2 if C3            ⊢ C1 if C3            (chain sufficient conditions)
    chainNec    C1 only if C2 ,  C2 only if C3  ⊢ C1 only if C3       (chain necessary conditions)
    iffIntro    C1 if C2 ,  C1 only if C2       ⊢ C1 if and only if C2
    mp          C1 if C2 ,  C2                  ⊢ C1
    mpNec       C1 only if C2 ,  C1             ⊢ C2
    conjIntro   C1 ,  C2                        ⊢ C1 and C2           (merge two claims)
    inst        every X v Y ,  Z is a X         ⊢ Z v Y               (apply a general rule)
    instNo      no X v Y ,  Z is a X            ⊢ Z v not Y
    chainEvery  every X is a Y ,  every Y v Z   ⊢ every X v Z         (merge through a shared kind)

  One meaning postulate is declared, not hidden: "Z is a X" entails "Z is X"
  (`Indef`). The bare kind "X" is how "every X" is lowered, so the postulate
  says the indefinite article adds nothing to predication.

  "Drop sentences entailed by others" is the use of a step: a sentence that is
  the conclusion of a checked step is entailed by its premises and can be left
  out of a summary without loss. A sentence dropped for any other reason is a
  judgement and is labelled as such in Blog.Summary, never claimed as entailed.
-/
import Formalisers.LangLib.Blog.Parser.Prose

namespace Formalisers.LangLib.Blog
open Formalisers.LangLibBlog.Prose

/-- Split on spaces, by structural recursion on characters (kernel-friendly). -/
def wordsAux : List Char → List Char → List String
  | [], acc => if acc.isEmpty then [] else [String.ofList acc.reverse]
  | c :: cs, acc =>
    if c = ' ' then (if acc.isEmpty then wordsAux cs [] else String.ofList acc.reverse :: wordsAux cs [])
    else wordsAux cs (c :: acc)

def toks (s : String) : List String := wordsAux s.toList []

/-- `y` is `x`, or `a x`, or `an x` (as word lists). -/
def isA (x y : Name) : Bool :=
  y.words == x.words || y.words == "a" :: x.words || y.words == "an" :: x.words

/-- The one declared meaning postulate: being "a X" is being X. -/
def Indef (env : Env) : Prop :=
  ∀ (e : String) (x y : Name), isA x y = true → env.rel "is" e y.key → env.rel "is" e x.key

inductive Rule where
  | chainSuff | chainNec | iffIntro | mp | mpNec | conjIntro | inst | instNo | chainEvery
deriving DecidableEq, Repr

def Rule.name : Rule → String
  | .chainSuff => "chain sufficient conditions"
  | .chainNec => "chain necessary conditions"
  | .iffIntro => "join if and only if"
  | .mp => "apply a sufficient condition"
  | .mpNec => "apply a necessary condition"
  | .conjIntro => "merge two claims"
  | .inst => "apply a general rule"
  | .instNo => "apply a prohibition"
  | .chainEvery => "merge through a shared kind"

def isVerb (w : Verb) : Bool := w.v == "is"

/-- One combination step on IR values. `none` means the rule does not apply. -/
def apply : Rule → List Sentence → Option Sentence
  | .chainSuff, [.suff a b, .suff b' c] => if b = b' then some (.suff a c) else none
  | .chainNec, [.nec a b, .nec b' c] => if b = b' then some (.nec a c) else none
  | .iffIntro, [.suff a b, .nec a' b'] => if a = a' ∧ b = b' then some (.iff a b) else none
  | .mp, [.suff a b, .assert b'] => if b = b' then some (.assert a) else none
  | .mpNec, [.nec a b, .assert a'] => if a = a' then some (.assert b) else none
  | .conjIntro, [.assert a, .assert b] => some (.conj a b)
  | .inst, [.assert (.every x v y), .assert (.rel w z x')] =>
      if isVerb w = true ∧ isA x x' = true then some (.assert (.rel v z y)) else none
  | .instNo, [.assert (.no x v y), .assert (.rel w z x')] =>
      if isVerb w = true ∧ isA x x' = true then some (.assert (.neg v z y)) else none
  | .chainEvery, [.assert (.every x w y'), .assert (.every y v z)] =>
      if isVerb w = true ∧ isA y y' = true then some (.assert (.every x v z)) else none
  | _, _ => none

theorem isVerb_eq {w : Verb} (h : isVerb w = true) : w.v = "is" := by
  unfold isVerb at h; simpa using h

/-- Every rule is sound: in any world satisfying the meaning postulate, if the
    premises hold then the conclusion holds. -/
theorem apply_sound (env : Env) (hI : Indef env) :
    ∀ (r : Rule) (ps : List Sentence) (s : Sentence),
      apply r ps = some s → (∀ p ∈ ps, lower env p) → lower env s := by
  intro r ps s hs hp
  unfold apply at hs
  split at hs
  · -- chainSuff
    rename_i a b b' c
    split at hs
    · rename_i hb; subst hb; cases hs
      have h1 := hp (.suff a b) (by simp); have h2 := hp (.suff b c) (by simp)
      simp only [lower] at h1 h2 ⊢; exact fun x => h1 (h2 x)
    · cases hs
  · rename_i a b b' c
    split at hs
    · rename_i hb; subst hb; cases hs
      have h1 := hp (.nec a b) (by simp); have h2 := hp (.nec b c) (by simp)
      simp only [lower] at h1 h2 ⊢; exact fun x => h2 (h1 x)
    · cases hs
  · rename_i a b a' b'
    split at hs
    · rename_i hab; obtain ⟨ha, hb⟩ := hab; subst ha; subst hb; cases hs
      have h1 := hp (.suff a b) (by simp); have h2 := hp (.nec a b) (by simp)
      simp only [lower] at h1 h2 ⊢; exact ⟨h2, h1⟩
    · cases hs
  · rename_i a b b'
    split at hs
    · rename_i hb; subst hb; cases hs
      have h1 := hp (.suff a b) (by simp); have h2 := hp (.assert b) (by simp)
      simp only [lower] at h1 h2 ⊢; exact h1 h2
    · cases hs
  · rename_i a b a'
    split at hs
    · rename_i ha; subst ha; cases hs
      have h1 := hp (.nec a b) (by simp); have h2 := hp (.assert a) (by simp)
      simp only [lower] at h1 h2 ⊢; exact h1 h2
    · cases hs
  · rename_i a b
    cases hs
    have h1 := hp (.assert a) (by simp); have h2 := hp (.assert b) (by simp)
    simp only [lower] at h1 h2 ⊢; exact ⟨h1, h2⟩
  · rename_i x v y w z x'
    split at hs
    · rename_i hc; obtain ⟨hw, hx⟩ := hc; cases hs
      have h1 := hp (.assert (.every x v y)) (by simp); have h2 := hp (.assert (.rel w z x')) (by simp)
      simp only [lower, lowerC] at h1 h2 ⊢
      rw [isVerb_eq hw] at h2
      exact h1 _ (hI _ x x' hx h2)
    · cases hs
  · rename_i x v y w z x'
    split at hs
    · rename_i hc; obtain ⟨hw, hx⟩ := hc; cases hs
      have h1 := hp (.assert (.no x v y)) (by simp); have h2 := hp (.assert (.rel w z x')) (by simp)
      simp only [lower, lowerC] at h1 h2 ⊢
      rw [isVerb_eq hw] at h2
      exact h1 _ (hI _ x x' hx h2)
    · cases hs
  · rename_i x w y' y v z
    split at hs
    · rename_i hc; obtain ⟨hw, hy⟩ := hc; cases hs
      have h1 := hp (.assert (.every x w y')) (by simp); have h2 := hp (.assert (.every y v z)) (by simp)
      simp only [lower, lowerC] at h1 h2 ⊢
      rw [isVerb_eq hw] at h1
      exact fun e he => h2 e (hI _ y y' hy (h1 e he))
    · cases hs
  · cases hs

/-! ## Derivations over a sentence database -/

/-- A sentence database: (id, Lean-ready sentence). -/
abbrev DB := List (String × String)

def lookup (db : DB) (i : String) : Option String := (db.find? (fun p => p.1 == i)).map (·.2)

def sentOf (db : DB) (i : String) : Option Sentence := (lookup db i).bind (fun s => parse (toks s))

structure Step where
  rule : Rule
  prem : List String
  concl : String

/-- A step is checked: its premises and conclusion parse, and the rule applied
    to the premises gives exactly the conclusion's IR. -/
def stepOk (db : DB) (st : Step) : Bool :=
  match st.prem.mapM (sentOf db), sentOf db st.concl with
  | some ps, some c => decide (apply st.rule ps = some c)
  | _, _ => false

/-- Steps in order; each premise is a base sentence or an earlier conclusion. -/
def chainOk (db : DB) : List String → List Step → Bool
  | _, [] => true
  | known, st :: rest => st.prem.all known.contains && stepOk db st && chainOk db (st.concl :: known) rest

/-- A database id holds in a world: it parses and its meaning is true. -/
def Holds (env : Env) (db : DB) (i : String) : Prop := ∃ s, sentOf db i = some s ∧ lower env s

theorem mapM_some_mem {f : String → Option Sentence} :
    ∀ {l : List String} {ps : List Sentence}, l.mapM f = some ps →
      ∀ p ∈ ps, ∃ i ∈ l, f i = some p := by
  intro l
  induction l with
  | nil => intro ps h p hp; simp at h; subst h; simp at hp
  | cons a t ih =>
    intro ps h p hp
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hp with h | h
    · exact ⟨a, by simp, h ▸ hb⟩
    · obtain ⟨i, hi, hfi⟩ := ih hbs p h; exact ⟨i, by simp [hi], hfi⟩

theorem stepOk_sound (env : Env) (hI : Indef env) (db : DB) (st : Step)
    (h : stepOk db st = true) (hp : ∀ i ∈ st.prem, Holds env db i) : Holds env db st.concl := by
  unfold stepOk at h
  split at h
  · rename_i ps c hps hc
    have ha : apply st.rule ps = some c := of_decide_eq_true h
    refine ⟨c, hc, apply_sound env hI st.rule ps c ha ?_⟩
    intro p hpm
    obtain ⟨i, hi, hfi⟩ := mapM_some_mem hps p hpm
    obtain ⟨s, hs, hl⟩ := hp i hi
    rw [hs] at hfi; cases hfi; exact hl
  · cases h

/-- The whole derivation is sound: if every base sentence holds, so does every
    conclusion. -/
theorem chainOk_sound (env : Env) (hI : Indef env) (db : DB) :
    ∀ (steps : List Step) (known : List String), chainOk db known steps = true →
      (∀ i ∈ known, Holds env db i) → ∀ st ∈ steps, Holds env db st.concl := by
  intro steps
  induction steps with
  | nil => intro _ _ _ st hst; simp at hst
  | cons st rest ih =>
    intro known h hk st' hst'
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨⟨hprem, hok⟩, hrest⟩ := h
    have hst : Holds env db st.concl := by
      apply stepOk_sound env hI db st hok
      intro i hi
      exact hk i (by simpa using (List.all_eq_true.mp hprem) i hi)
    have hk' : ∀ i ∈ st.concl :: known, Holds env db i := by
      intro i hi
      rcases List.mem_cons.mp hi with h | h
      · exact h ▸ hst
      · exact hk i h
    rcases List.mem_cons.mp hst' with h | h
    · exact h ▸ hst
    · exact ih _ hrest hk' st' h

/-- The bookkeeping half of `chainOk`: each premise is a base id or an earlier
    conclusion. Cheap for the kernel (no parsing). -/
def premsOk : List String → List Step → Bool
  | _, [] => true
  | known, st :: rest => st.prem.all known.contains && premsOk (st.concl :: known) rest

/-- `chainOk` splits into the bookkeeping and the per-step checks, so each
    step can be kernel-checked in its own module. -/
theorem chainOk_of_parts (db : DB) :
    ∀ (steps : List Step) (known : List String), premsOk known steps = true →
      steps.all (stepOk db) = true → chainOk db known steps = true := by
  intro steps
  induction steps with
  | nil => intro _ _ _; rfl
  | cons st rest ih =>
    intro known hp hs
    simp only [premsOk, Bool.and_eq_true] at hp
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [chainOk, Bool.and_eq_true]
    exact ⟨⟨hp.1, hs.1⟩, ih _ hp.2 hs.2⟩

end Formalisers.LangLib.Blog
