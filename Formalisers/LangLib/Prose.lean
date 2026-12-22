/-
  Formalisers.LangLib.Prose — the second slice: a prose grammar readable by people.

  Noun phrases are free runs of words; verbs and connectives are declared
  keywords that a noun phrase can never contain. Segmentation of a sentence
  into noun phrases and keywords is therefore deterministic, and the general
  round-trip theorem `parse_render` holds for every sentence the grammar
  admits.

  Clauses
    X holds.                    atom
    X v.                        intransitive        v X
    X v Y.                      relation            v X Y
    X never v Y.                negation            ¬ v X Y
    X must v Y.                 obligation          must (v X Y)
    every X v Y.                universal           ∀ e, is e X → v e Y
    no X v Y.                   universal negative  ∀ e, is e X → ¬ v e Y

  Sentences
    C.                          assertion
    C1 if C2.                   sufficient          C2 → C1
    C1 only if C2.              necessary           C1 → C2
    C1 if and only if C2.       biconditional       C1 ↔ C2
    C1 and C2.                  conjunction         C1 ∧ C2
-/
import Formalisers.LangLib.Lexicon

set_option maxRecDepth 100000
-- the clause parser has many patterns; generating its equation lemmas needs a
-- larger budget than the default
set_option maxHeartbeats 4000000

namespace Formalisers.LangLib.Prose
open Formalisers.LangLib.Lexicon

/-! ## § 1  Words, names and verbs -/

def isKw (w : String) : Bool := grammarWords.contains w || verbs.contains w

def okWord (w : String) : Bool :=
  !(w == "") && !(w.toList.contains ' ') && !(isKw w)

theorem isKw_false_of_okWord {w : String} (h : okWord w = true) : isKw w = false := by
  unfold okWord at h; cases hk : isKw w <;> simp_all

/-- A noun phrase: a non-empty run of words, none of them a keyword. -/
structure Name where
  words : List String
  ne    : words ≠ []
  ok    : words.all okWord = true

/-- A declared verb. -/
structure Verb where
  v  : String
  ok : verbs.contains v = true

theorem verbs_disjoint_grammar : grammarWords.all (fun g => !(verbs.contains g)) = true := by
  decide +kernel

theorem Verb.ne_grammar (v : Verb) (g : String) (hg : grammarWords.contains g = true) :
    v.v ≠ g := by
  intro h
  have hall := verbs_disjoint_grammar
  rw [List.all_eq_true] at hall
  have := hall g (List.contains_iff_mem.mp hg)
  rw [← h, v.ok] at this
  simp at this

theorem Verb.kw (v : Verb) : Formalisers.LangLib.Prose.isKw v.v = true := by
  show (grammarWords.contains v.v || verbs.contains v.v) = true
  rw [v.ok]; simp

theorem Name.ext' {a b : Name} (h : a.words = b.words) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance : DecidableEq Name := fun a b =>
  if h : a.words = b.words then isTrue (Name.ext' h)
  else isFalse (fun e => h (e ▸ rfl))

theorem Verb.ext' {a b : Verb} (h : a.v = b.v) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance : DecidableEq Verb := fun a b =>
  if h : a.v = b.v then isTrue (Verb.ext' h)
  else isFalse (fun e => h (e ▸ rfl))

/-! ## § 2  Segmentation -/

inductive Seg where
  | kw   (k : String)
  | name (ws : List String)
deriving DecidableEq, Repr

def segment : List String → List Seg
  | [] => []
  | w :: ws =>
    if isKw w then .kw w :: segment ws
    else match segment ws with
      | .name n :: rest => .name (w :: n) :: rest
      | rest => .name [w] :: rest

theorem segment_kw {k : String} (hk : isKw k = true) (ys : List String) :
    segment (k :: ys) = .kw k :: segment ys := by
  simp [segment, hk]

theorem segment_append_kw {k : String} (hk : isKw k = true) (ys : List String) :
    ∀ xs : List String, segment (xs ++ k :: ys) = segment xs ++ .kw k :: segment ys
  | [] => by simp [segment_kw hk, segment]
  | w :: xs => by
    have ih := segment_append_kw hk ys xs
    by_cases hw : isKw w = true
    · simp [segment, hw, ih]
    · simp only [List.cons_append, segment, hw, ih]
      cases h : segment xs with
      | nil => simp
      | cons s rest =>
        cases s with
        | kw k' => simp
        | name n => simp

theorem segment_name : ∀ (ws : List String), ws ≠ [] → ws.all okWord = true →
    segment ws = [.name ws]
  | [], hne, _ => absurd rfl hne
  | [w], _, hok => by
    have : okWord w = true := by simpa using hok
    simp [segment, isKw_false_of_okWord this]
  | w :: w' :: ws, _, hok => by
    have hw : okWord w = true := by simp at hok; exact hok.1
    have hrest : (w' :: ws).all okWord = true := by simp at hok ⊢; exact hok.2
    have ih := segment_name (w' :: ws) (by simp) hrest
    rw [segment, if_neg (by simp [isKw_false_of_okWord hw]), ih]

theorem Name.segment (x : Name) : segment x.words = [.name x.words] :=
  segment_name x.words x.ne x.ok

/-! ## § 3  The IR -/

/-- An auxiliary for negation (do, does, did). -/
structure AuxW where
  w  : String
  ok : auxWords.contains w = true

theorem AuxW.ext' {a b : AuxW} (h : a.w = b.w) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance : DecidableEq AuxW := fun a b =>
  if h : a.w = b.w then isTrue (AuxW.ext' h) else isFalse (fun e => h (e ▸ rfl))

def mkAux (w : String) : Option AuxW :=
  if h : auxWords.contains w = true then some ⟨w, h⟩ else none

theorem mkAux_w (a : AuxW) : mkAux a.w = some a := by
  unfold mkAux; rw [dif_pos a.ok]

/-- A modal verb. -/
structure ModW where
  w  : String
  ok : modalWords.contains w = true

theorem ModW.ext' {a b : ModW} (h : a.w = b.w) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance : DecidableEq ModW := fun a b =>
  if h : a.w = b.w then isTrue (ModW.ext' h) else isFalse (fun e => h (e ▸ rfl))

def mkMod (w : String) : Option ModW :=
  if h : modalWords.contains w = true then some ⟨w, h⟩ else none

theorem mkMod_w (m : ModW) : mkMod m.w = some m := by
  unfold mkMod; rw [dif_pos m.ok]

/-- Relative pronoun of a relative clause. -/
inductive RelW where
  | who | which
deriving DecidableEq, Repr

def RelW.word : RelW → String
  | .who => "who" | .which => "which"

def mkRelW : String → Option RelW
  | "who" => some .who | "which" => some .which | _ => none

theorem mkRelW_word (r : RelW) : mkRelW r.word = some r := by cases r <;> rfl

inductive Clause where
  | atom    (x : Name)
  | intrans (v : Verb) (x : Name)
  | rel     (v : Verb) (x y : Name)
  | neg     (v : Verb) (x y : Name)
  | must    (v : Verb) (x y : Name)
  | every   (x : Name) (v : Verb) (y : Name)
  | no      (x : Name) (v : Verb) (y : Name)
  /-- X who|which rv RY v Y : the subject carries a relative clause. -/
  | relS     (x : Name) (r : RelW) (rv : Verb) (ry : Name) (v : Verb) (y : Name)
  /-- every X who|which rv RY v Y -/
  | everyRel (x : Name) (r : RelW) (rv : Verb) (ry : Name) (v : Verb) (y : Name)
  /-- no X who|which rv RY v Y -/
  | noRel    (x : Name) (r : RelW) (rv : Verb) (ry : Name) (v : Verb) (y : Name)
  /-- X v Y who|which rv RZ : the object carries a relative clause. -/
  | relO     (v : Verb) (x y : Name) (r : RelW) (rv : Verb) (rz : Name)
  /-- X m v Y (modal). -/
  | modal    (m : ModW) (v : Verb) (x y : Name)
  /-- X m v (modal, no object). -/
  | modalI   (m : ModW) (v : Verb) (x : Name)
  /-- X does|do|did not v Y -/
  | negDo    (a : AuxW) (v : Verb) (x y : Name)
  /-- X does|do|did not v -/
  | negDoI   (a : AuxW) (v : Verb) (x : Name)
  /-- X v not Y (e.g. "the rule is not final") -/
  | negV     (v : Verb) (x y : Name)
  /-- X m not v Y (e.g. "a model should not decide the meaning") -/
  | modalNeg (m : ModW) (v : Verb) (x y : Name)
  /-- X who|which rv v Y : intransitive relative clause on the subject. -/
  | relSI     (x : Name) (r : RelW) (rv : Verb) (v : Verb) (y : Name)
  /-- every X who|which rv v Y -/
  | everyRelI (x : Name) (r : RelW) (rv : Verb) (v : Verb) (y : Name)
  /-- no X who|which rv v Y -/
  | noRelI    (x : Name) (r : RelW) (rv : Verb) (v : Verb) (y : Name)
  /-- X v Y who|which rv : intransitive relative clause on the object. -/
  | relOI     (v : Verb) (x y : Name) (r : RelW) (rv : Verb)
  /-- X v Y which|who Z rv : object-gap relative on the object ("the problems which Elan targets"). -/
  | relOG     (v : Verb) (x y : Name) (r : RelW) (z : Name) (rv : Verb)
  /-- X which|who Z rv v Y : object-gap relative on the subject ("the experiment which the author ran is ..."). -/
  | relSG     (x : Name) (r : RelW) (z : Name) (rv : Verb) (v : Verb) (y : Name)
  /-- X who|which m rv RY v Y : modal inside a subject relative clause. -/
  | relSM     (x : Name) (r : RelW) (m : ModW) (rv : Verb) (ry : Name) (v : Verb) (y : Name)
  /-- X v Y who|which m rv RZ : modal inside an object relative clause. -/
  | relOM     (v : Verb) (x y : Name) (r : RelW) (m : ModW) (rv : Verb) (rz : Name)
deriving DecidableEq

/-- A subordinator word. -/
structure SubW where
  w  : String
  ok : subWords.contains w = true

theorem SubW.ext' {a b : SubW} (h : a.w = b.w) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance : DecidableEq SubW := fun a b =>
  if h : a.w = b.w then isTrue (SubW.ext' h) else isFalse (fun e => h (e ▸ rfl))

def mkSub (w : String) : Option SubW :=
  if h : subWords.contains w = true then some ⟨w, h⟩ else none

theorem mkSub_w (k : SubW) : mkSub k.w = some k := by
  unfold mkSub; rw [dif_pos k.ok]

inductive Sentence where
  | assert (c : Clause)
  | suff   (c1 c2 : Clause)
  | nec    (c1 c2 : Clause)
  | iff    (c1 c2 : Clause)
  | conj   (c1 c2 : Clause)
  /-- C1 sub C2 (subordinate clause after the main clause). -/
  | sub    (k : SubW) (c1 c2 : Clause)
deriving DecidableEq

def Sentence.isSub : Sentence → Bool
  | .sub .. => true
  | _ => false

/-! ## § 4  Rendering -/

def renderC : Clause → List String
  | .atom x      => x.words ++ ["holds"]
  | .intrans v x => x.words ++ [v.v]
  | .rel v x y   => x.words ++ v.v :: y.words
  | .neg v x y   => x.words ++ "never" :: v.v :: y.words
  | .must v x y  => x.words ++ "must" :: v.v :: y.words
  | .every x v y => "every" :: (x.words ++ v.v :: y.words)
  | .no x v y    => "no" :: (x.words ++ v.v :: y.words)
  | .relS x r rv ry v y => x.words ++ r.word :: rv.v :: (ry.words ++ v.v :: y.words)
  | .everyRel x r rv ry v y => "every" :: (x.words ++ r.word :: rv.v :: (ry.words ++ v.v :: y.words))
  | .noRel x r rv ry v y => "no" :: (x.words ++ r.word :: rv.v :: (ry.words ++ v.v :: y.words))
  | .relO v x y r rv rz => x.words ++ v.v :: (y.words ++ r.word :: rv.v :: rz.words)
  | .modal m v x y => x.words ++ m.w :: v.v :: y.words
  | .modalI m v x => x.words ++ m.w :: v.v :: []
  | .negDo a v x y => x.words ++ a.w :: "not" :: v.v :: y.words
  | .negDoI a v x => x.words ++ a.w :: "not" :: v.v :: []
  | .negV v x y => x.words ++ v.v :: "not" :: y.words
  | .modalNeg m v x y => x.words ++ m.w :: "not" :: v.v :: y.words
  | .relSI x r rv v y => x.words ++ r.word :: rv.v :: v.v :: y.words
  | .everyRelI x r rv v y => "every" :: (x.words ++ r.word :: rv.v :: v.v :: y.words)
  | .noRelI x r rv v y => "no" :: (x.words ++ r.word :: rv.v :: v.v :: y.words)
  | .relOI v x y r rv => x.words ++ v.v :: (y.words ++ r.word :: rv.v :: [])
  | .relOG v x y r z rv => x.words ++ v.v :: (y.words ++ r.word :: (z.words ++ rv.v :: []))
  | .relSG x r z rv v y => x.words ++ r.word :: (z.words ++ rv.v :: v.v :: y.words)
  | .relSM x r m rv ry v y => x.words ++ r.word :: m.w :: rv.v :: (ry.words ++ v.v :: y.words)
  | .relOM v x y r m rv rz => x.words ++ v.v :: (y.words ++ r.word :: m.w :: rv.v :: rz.words)

def render : Sentence → List String
  | .assert c   => renderC c
  | .suff c1 c2 => renderC c1 ++ "if" :: renderC c2
  | .nec c1 c2  => renderC c1 ++ "only" :: "if" :: renderC c2
  | .iff c1 c2  => renderC c1 ++ "if" :: "and" :: "only" :: "if" :: renderC c2
  | .conj c1 c2 => renderC c1 ++ "and" :: renderC c2
  | .sub k c1 c2 => renderC c1 ++ k.w :: renderC c2

/-- What `segment` produces for a rendered clause. -/
def segsC : Clause → List Seg
  | .atom x      => [.name x.words, .kw "holds"]
  | .intrans v x => [.name x.words, .kw v.v]
  | .rel v x y   => [.name x.words, .kw v.v, .name y.words]
  | .neg v x y   => [.name x.words, .kw "never", .kw v.v, .name y.words]
  | .must v x y  => [.name x.words, .kw "must", .kw v.v, .name y.words]
  | .every x v y => [.kw "every", .name x.words, .kw v.v, .name y.words]
  | .no x v y    => [.kw "no", .name x.words, .kw v.v, .name y.words]
  | .relS x r rv ry v y => [.name x.words, .kw r.word, .kw rv.v, .name ry.words, .kw v.v, .name y.words]
  | .everyRel x r rv ry v y =>
      [.kw "every", .name x.words, .kw r.word, .kw rv.v, .name ry.words, .kw v.v, .name y.words]
  | .noRel x r rv ry v y =>
      [.kw "no", .name x.words, .kw r.word, .kw rv.v, .name ry.words, .kw v.v, .name y.words]
  | .relO v x y r rv rz => [.name x.words, .kw v.v, .name y.words, .kw r.word, .kw rv.v, .name rz.words]
  | .modal m v x y => [.name x.words, .kw m.w, .kw v.v, .name y.words]
  | .modalI m v x => [.name x.words, .kw m.w, .kw v.v]
  | .negDo a v x y => [.name x.words, .kw a.w, .kw "not", .kw v.v, .name y.words]
  | .negDoI a v x => [.name x.words, .kw a.w, .kw "not", .kw v.v]
  | .negV v x y => [.name x.words, .kw v.v, .kw "not", .name y.words]
  | .modalNeg m v x y => [.name x.words, .kw m.w, .kw "not", .kw v.v, .name y.words]
  | .relSI x r rv v y => [.name x.words, .kw r.word, .kw rv.v, .kw v.v, .name y.words]
  | .everyRelI x r rv v y => [.kw "every", .name x.words, .kw r.word, .kw rv.v, .kw v.v, .name y.words]
  | .noRelI x r rv v y => [.kw "no", .name x.words, .kw r.word, .kw rv.v, .kw v.v, .name y.words]
  | .relOI v x y r rv => [.name x.words, .kw v.v, .name y.words, .kw r.word, .kw rv.v]
  | .relOG v x y r z rv => [.name x.words, .kw v.v, .name y.words, .kw r.word, .name z.words, .kw rv.v]
  | .relSG x r z rv v y => [.name x.words, .kw r.word, .name z.words, .kw rv.v, .kw v.v, .name y.words]
  | .relSM x r m rv ry v y =>
      [.name x.words, .kw r.word, .kw m.w, .kw rv.v, .name ry.words, .kw v.v, .name y.words]
  | .relOM v x y r m rv rz =>
      [.name x.words, .kw v.v, .name y.words, .kw r.word, .kw m.w, .kw rv.v, .name rz.words]

private theorem kwG (g : String) (h : grammarWords.contains g = true) : isKw g = true := by
  show (grammarWords.contains g || verbs.contains g) = true
  rw [h]; rfl

theorem RelW.kw (r : RelW) : isKw r.word = true := by
  cases r <;> exact kwG _ (by decide)

theorem mod_in_grammar : modalWords.all (fun w => grammarWords.contains w) = true := by decide

theorem ModW.kw (m : ModW) : isKw m.w = true := by
  have h := mod_in_grammar; rw [List.all_eq_true] at h
  exact kwG _ (h m.w (List.contains_iff_mem.mp m.ok))

theorem ModW.ne_of_not_mem (m : ModW) (k : String) (hk : modalWords.contains k = false) : m.w ≠ k := by
  intro h; have := m.ok; rw [h, hk] at this; exact absurd this (by decide)

theorem aux_in_grammar : auxWords.all (fun w => grammarWords.contains w) = true := by decide

theorem AuxW.kw (a : AuxW) : isKw a.w = true := by
  have h := aux_in_grammar; rw [List.all_eq_true] at h
  exact kwG _ (h a.w (List.contains_iff_mem.mp a.ok))

theorem AuxW.ne_of_not_mem (a : AuxW) (k : String) (hk : auxWords.contains k = false) : a.w ≠ k := by
  intro h; have := a.ok; rw [h, hk] at this; exact absurd this (by decide)

theorem mkAux_mod (m : ModW) : mkAux m.w = none := by
  unfold mkAux
  have : auxWords.contains m.w = false := by
    have hd : modalWords.all (fun w => !auxWords.contains w) = true := by decide
    rw [List.all_eq_true] at hd
    have := hd m.w (List.contains_iff_mem.mp m.ok)
    cases h : auxWords.contains m.w
    · rfl
    · rw [h] at this; exact absurd this (by decide)
  rw [dif_neg (by rw [this]; decide)]

private theorem kw_not : isKw "not" = true := kwG _ (by decide)

theorem segment_renderC (c : Clause) : segment (renderC c) = segsC c := by
  cases c with
  | atom x =>
    simp [renderC, segsC, segment_append_kw (kwG "holds" (by decide)), x.segment, segment]
  | intrans v x =>
    simp [renderC, segsC, segment_append_kw v.kw, x.segment, segment]
  | rel v x y =>
    simp [renderC, segsC, segment_append_kw v.kw, x.segment, y.segment]
  | neg v x y =>
    simp [renderC, segsC, segment_append_kw (kwG "never" (by decide)),
      segment_kw v.kw, y.segment, x.segment]
  | must v x y =>
    simp [renderC, segsC, segment_append_kw (kwG "must" (by decide)),
      segment_kw v.kw, y.segment, x.segment]
  | every x v y =>
    simp [renderC, segsC, segment_kw (kwG "every" (by decide)),
      segment_append_kw v.kw, x.segment, y.segment]
  | no x v y =>
    simp [renderC, segsC, segment_kw (kwG "no" (by decide)),
      segment_append_kw v.kw, x.segment, y.segment]
  | relS x r rv ry v y =>
    simp [renderC, segsC, segment_append_kw r.kw, segment_kw rv.kw,
      segment_append_kw v.kw, x.segment, ry.segment, y.segment]
  | everyRel x r rv ry v y =>
    simp [renderC, segsC, segment_kw (kwG "every" (by decide)), segment_append_kw r.kw,
      segment_kw rv.kw, segment_append_kw v.kw, x.segment, ry.segment, y.segment]
  | noRel x r rv ry v y =>
    simp [renderC, segsC, segment_kw (kwG "no" (by decide)), segment_append_kw r.kw,
      segment_kw rv.kw, segment_append_kw v.kw, x.segment, ry.segment, y.segment]
  | relO v x y r rv rz =>
    simp [renderC, segsC, segment_append_kw v.kw, segment_append_kw r.kw,
      segment_kw rv.kw, x.segment, y.segment, rz.segment]
  | modal m v x y =>
    simp [renderC, segsC, segment_append_kw m.kw, segment_kw v.kw, x.segment, y.segment]
  | modalI m v x =>
    simp [renderC, segsC, segment_append_kw m.kw, x.segment, segment, v.kw]
  | negDo a v x y =>
    simp [renderC, segsC, segment_append_kw a.kw, segment_kw kw_not, segment_kw v.kw, x.segment, y.segment]
  | negDoI a v x =>
    simp [renderC, segsC, segment_append_kw a.kw, x.segment, segment, v.kw, kw_not]
  | negV v x y =>
    simp [renderC, segsC, segment_append_kw v.kw, segment_kw kw_not, x.segment, y.segment]
  | modalNeg m v x y =>
    simp [renderC, segsC, segment_append_kw m.kw, segment_kw kw_not, segment_kw v.kw, x.segment, y.segment]
  | relSI x r rv v y =>
    simp [renderC, segsC, segment_append_kw r.kw, segment_kw rv.kw, segment_kw v.kw, x.segment, y.segment]
  | everyRelI x r rv v y =>
    simp [renderC, segsC, segment_kw (kwG "every" (by decide)), segment_append_kw r.kw,
      segment_kw rv.kw, segment_kw v.kw, x.segment, y.segment]
  | noRelI x r rv v y =>
    simp [renderC, segsC, segment_kw (kwG "no" (by decide)), segment_append_kw r.kw,
      segment_kw rv.kw, segment_kw v.kw, x.segment, y.segment]
  | relOI v x y r rv =>
    simp [renderC, segsC, segment_append_kw v.kw, segment_append_kw r.kw, x.segment, y.segment,
      segment, rv.kw]
  | relOG v x y r z rv =>
    simp [renderC, segsC, segment_append_kw v.kw, segment_append_kw r.kw, segment_append_kw rv.kw,
      x.segment, y.segment, z.segment, segment]
  | relSG x r z rv v y =>
    simp [renderC, segsC, segment_append_kw r.kw, segment_append_kw rv.kw, segment_kw v.kw,
      x.segment, y.segment, z.segment]
  | relSM x r m rv ry v y =>
    simp [renderC, segsC, segment_append_kw r.kw, segment_kw m.kw, segment_kw rv.kw,
      segment_append_kw v.kw, x.segment, ry.segment, y.segment]
  | relOM v x y r m rv rz =>
    simp [renderC, segsC, segment_append_kw v.kw, segment_append_kw r.kw, segment_kw m.kw,
      segment_kw rv.kw, x.segment, y.segment, rz.segment]

/-! ## § 5  Parsing -/

def mkName (ws : List String) : Option Name :=
  if h : ws ≠ [] ∧ ws.all okWord = true then some ⟨ws, h.1, h.2⟩ else none

def mkVerb (v : String) : Option Verb :=
  if h : verbs.contains v = true then some ⟨v, h⟩ else none

theorem mkName_words (x : Name) : mkName x.words = some x := by
  unfold mkName; rw [dif_pos ⟨x.ne, x.ok⟩]

theorem mkVerb_v (v : Verb) : mkVerb v.v = some v := by
  unfold mkVerb; rw [dif_pos v.ok]

def parseClause : List Seg → Option Clause
  | [.name x, .kw "holds"] => (mkName x).map .atom
  | [.name x, .kw "never", .kw v, .name y] => do pure (.neg (← mkVerb v) (← mkName x) (← mkName y))
  | [.name x, .kw "must", .kw v, .name y] => do pure (.must (← mkVerb v) (← mkName x) (← mkName y))
  | [.name x, .kw v, .kw "not", .name y] => do pure (.negV (← mkVerb v) (← mkName x) (← mkName y))
  | [.name x, .kw a, .kw "not", .kw v] => do pure (.negDoI (← mkAux a) (← mkVerb v) (← mkName x))
  | [.name x, .kw a, .kw "not", .kw v, .name y] =>
    match mkAux a with
    | some a' => do pure (.negDo a' (← mkVerb v) (← mkName x) (← mkName y))
    | none => do pure (.modalNeg (← mkMod a) (← mkVerb v) (← mkName x) (← mkName y))
  | [.name x, .kw rw, .kw rv, .kw v, .name y] => do
      pure (.relSI (← mkName x) (← mkRelW rw) (← mkVerb rv) (← mkVerb v) (← mkName y))
  | [.kw "every", .name x, .kw rw, .kw rv, .kw v, .name y] => do
      pure (.everyRelI (← mkName x) (← mkRelW rw) (← mkVerb rv) (← mkVerb v) (← mkName y))
  | [.kw "no", .name x, .kw rw, .kw rv, .kw v, .name y] => do
      pure (.noRelI (← mkName x) (← mkRelW rw) (← mkVerb rv) (← mkVerb v) (← mkName y))
  | [.name x, .kw v, .name y, .kw rw, .kw rv] => do
      pure (.relOI (← mkVerb v) (← mkName x) (← mkName y) (← mkRelW rw) (← mkVerb rv))
  | [.name x, .kw m, .kw v, .name y] => do pure (.modal (← mkMod m) (← mkVerb v) (← mkName x) (← mkName y))
  | [.name x, .kw m, .kw v] => do pure (.modalI (← mkMod m) (← mkVerb v) (← mkName x))
  | [.name x, .kw v] => do pure (.intrans (← mkVerb v) (← mkName x))
  | [.name x, .kw v, .name y] => do pure (.rel (← mkVerb v) (← mkName x) (← mkName y))
  | [.kw "every", .name x, .kw v, .name y] => do pure (.every (← mkName x) (← mkVerb v) (← mkName y))
  | [.kw "no", .name x, .kw v, .name y] => do pure (.no (← mkName x) (← mkVerb v) (← mkName y))
  | [.name x, .kw rw, .kw rv, .name ry, .kw v, .name y] => do
      pure (.relS (← mkName x) (← mkRelW rw) (← mkVerb rv) (← mkName ry) (← mkVerb v) (← mkName y))
  | [.name x, .kw rw, .kw m, .kw rv, .name ry, .kw v, .name y] => do
      pure (.relSM (← mkName x) (← mkRelW rw) (← mkMod m) (← mkVerb rv) (← mkName ry) (← mkVerb v) (← mkName y))
  | [.name x, .kw v, .name y, .kw rw, .kw m, .kw rv, .name rz] => do
      pure (.relOM (← mkVerb v) (← mkName x) (← mkName y) (← mkRelW rw) (← mkMod m) (← mkVerb rv) (← mkName rz))
  | [.name x, .kw "which", .name z, .kw rv, .kw v, .name y] => do
      pure (.relSG (← mkName x) .which (← mkName z) (← mkVerb rv) (← mkVerb v) (← mkName y))
  | [.name x, .kw "who", .name z, .kw rv, .kw v, .name y] => do
      pure (.relSG (← mkName x) .who (← mkName z) (← mkVerb rv) (← mkVerb v) (← mkName y))
  | [.name x, .kw v, .name y, .kw rw, .name z, .kw rv] => do
      pure (.relOG (← mkVerb v) (← mkName x) (← mkName y) (← mkRelW rw) (← mkName z) (← mkVerb rv))
  | [.name x, .kw v, .name y, .kw rw, .kw rv, .name rz] => do
      pure (.relO (← mkVerb v) (← mkName x) (← mkName y) (← mkRelW rw) (← mkVerb rv) (← mkName rz))
  | [.kw "every", .name x, .kw rw, .kw rv, .name ry, .kw v, .name y] => do
      pure (.everyRel (← mkName x) (← mkRelW rw) (← mkVerb rv) (← mkName ry) (← mkVerb v) (← mkName y))
  | [.kw "no", .name x, .kw rw, .kw rv, .name ry, .kw v, .name y] => do
      pure (.noRel (← mkName x) (← mkRelW rw) (← mkVerb rv) (← mkName ry) (← mkVerb v) (← mkName y))
  | _ => none

private theorem gw (s : String) (h : grammarWords.contains s = true := by decide) :
    grammarWords.contains s = true := h

theorem parseClause_segsC (c : Clause) : parseClause (segsC c) = some c := by
  cases c with
  | atom x => simp [segsC, parseClause, mkName_words]
  | intrans v x =>
    have h1 := v.ne_grammar "holds" (gw "holds")
    simp only [segsC, parseClause]
    simp [mkName_words, mkVerb_v]
  | rel v x y => simp [segsC, parseClause, mkName_words, mkVerb_v]
  | neg v x y => simp [segsC, parseClause, mkName_words, mkVerb_v]
  | must v x y => simp [segsC, parseClause, mkName_words, mkVerb_v]
  | every x v y => simp [segsC, parseClause, mkName_words, mkVerb_v]
  | no x v y => simp [segsC, parseClause, mkName_words, mkVerb_v]
  | relS x r rv ry v y => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word]
  | everyRel x r rv ry v y => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word]
  | noRel x r rv ry v y => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word]
  | relO v x y r rv rz =>
    have h1 := v.ne_grammar "which" (by decide)
    have h2 := v.ne_grammar "who" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word, h1, h2]
  | modal m v x y =>
    have h1 := m.ne_of_not_mem "never" (by decide)
    have h2 := m.ne_of_not_mem "must" (by decide)
    have h3 := v.ne_grammar "not" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, mkMod_w, h1, h2, h3]
  | modalI m v x => simp [segsC, parseClause, mkName_words, mkVerb_v, mkMod_w]
  | negDo a v x y =>
    have h1 := a.ne_of_not_mem "never" (by decide)
    have h2 := a.ne_of_not_mem "must" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, mkAux_w, h1, h2]
  | negDoI a v x =>
    have h1 := a.ne_of_not_mem "never" (by decide)
    have h2 := a.ne_of_not_mem "must" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, mkAux_w, h1, h2]
  | negV v x y =>
    have h1 := v.ne_grammar "never" (by decide)
    have h2 := v.ne_grammar "must" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, h1, h2]
  | modalNeg m v x y =>
    have h1 := m.ne_of_not_mem "never" (by decide)
    have h2 := m.ne_of_not_mem "must" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, mkMod_w, mkAux_mod, h1, h2]
  | relSI x r rv v y =>
    have h1 := rv.ne_grammar "not" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word, h1]
  | everyRelI x r rv v y => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word]
  | noRelI x r rv v y => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word]
  | relOI v x y r rv => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word]
  | relOG v x y r z rv =>
    have h1 := v.ne_grammar "which" (by decide)
    have h2 := v.ne_grammar "who" (by decide)
    simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word, h1, h2]
  | relSG x r z rv v y =>
    cases r <;> simp [segsC, parseClause, mkName_words, mkVerb_v, RelW.word]
  | relSM x r m rv ry v y => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word, mkMod_w]
  | relOM v x y r m rv rz => simp [segsC, parseClause, mkName_words, mkVerb_v, mkRelW_word, mkMod_w]

def breakAt (k : String) : List Seg → Option (List Seg × List Seg)
  | [] => none
  | s :: r => if s = .kw k then some ([], r) else (breakAt k r).map (fun p => (s :: p.1, p.2))

theorem breakAt_append (k : String) (l2 : List Seg) :
    ∀ l1 : List Seg, (∀ s ∈ l1, s ≠ .kw k) → breakAt k (l1 ++ .kw k :: l2) = some (l1, l2)
  | [], _ => by simp [breakAt]
  | s :: l1, h => by
    have hs : s ≠ .kw k := h s (by simp)
    have ih := breakAt_append k l2 l1 (fun t ht => h t (by simp [ht]))
    simp [breakAt, hs, ih]

theorem breakAt_none (k : String) :
    ∀ l : List Seg, (∀ s ∈ l, s ≠ .kw k) → breakAt k l = none
  | [], _ => by simp [breakAt]
  | s :: l, h => by
    have hs : s ≠ .kw k := h s (by simp)
    have ih := breakAt_none k l (fun t ht => h t (by simp [ht]))
    simp [breakAt, hs, ih]

/-- What follows the first "if": the biconditional tail, or a necessary
    condition (the part before "if" ends with "only"), or a sufficient one. -/
def parseIfTail (l r : List Seg) : Option Sentence :=
  match r with
  | .kw "and" :: .kw "only" :: .kw "if" :: r' => do pure (.iff (← parseClause l) (← parseClause r'))
  | _ =>
    match l.reverse with
    | .kw "only" :: rl => do pure (.nec (← parseClause rl.reverse) (← parseClause r))
    | _ => do pure (.suff (← parseClause l) (← parseClause r))

def parseCore (segs : List Seg) : Option Sentence :=
  match breakAt "if" segs with
  | some (l, r) => parseIfTail l r
  | none =>
    match breakAt "and" segs with
    | some (l, r) => do pure (.conj (← parseClause l) (← parseClause r))
    | none => (parseClause segs).map .assert

theorem sub_in_grammar : subWords.all (fun w => grammarWords.contains w) = true := by decide

theorem SubW.kw (k : SubW) : isKw k.w = true := by
  have h := sub_in_grammar; rw [List.all_eq_true] at h
  have := h k.w (List.contains_iff_mem.mp k.ok)
  show (grammarWords.contains k.w || verbs.contains k.w) = true
  rw [this]; rfl

theorem Verb.not_sub (v : Verb) : subWords.contains v.v = false := by
  cases h : subWords.contains v.v
  · rfl
  · have hg := sub_in_grammar; rw [List.all_eq_true] at hg
    exact absurd rfl (v.ne_grammar v.v (hg v.v (List.contains_iff_mem.mp h)))

def noSubSeg : Seg → Bool
  | .kw k => !subWords.contains k
  | .name _ => true

/-- Find the first subordinator keyword. -/
def breakAtSub : List Seg → Option (List Seg × String × List Seg)
  | [] => none
  | .name n :: r => (breakAtSub r).map (fun p => (.name n :: p.1, p.2.1, p.2.2))
  | .kw k :: r =>
    if subWords.contains k then some ([], k, r)
    else (breakAtSub r).map (fun p => (.kw k :: p.1, p.2.1, p.2.2))

theorem noSubSeg_kw {j : String} (h : noSubSeg (.kw j) = true) : subWords.contains j = false := by
  cases hj : subWords.contains j
  · rfl
  · simp only [noSubSeg, hj] at h; exact absurd h (by decide)

theorem breakAtSub_append (r : List Seg) :
    ∀ l : List Seg, l.all noSubSeg = true → ∀ {k : String}, subWords.contains k = true →
      breakAtSub (l ++ .kw k :: r) = some (l, k, r)
  | [], _, k, hk => by
    show breakAtSub (.kw k :: r) = _
    simp only [breakAtSub, hk, ↓reduceIte]
  | .name n :: l, h, k, hk => by
    rw [List.all_cons, Bool.and_eq_true] at h
    show breakAtSub (.name n :: (l ++ .kw k :: r)) = _
    rw [breakAtSub, breakAtSub_append r l h.2 hk]; rfl
  | .kw j :: l, h, k, hk => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have hj := noSubSeg_kw h.1
    show breakAtSub (.kw j :: (l ++ .kw k :: r)) = _
    rw [breakAtSub, hj]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [breakAtSub_append r l h.2 hk]; rfl

theorem breakAtSub_segment_none : ∀ ws : List String,
    (∀ w ∈ ws, subWords.contains w = false) → breakAtSub (segment ws) = none
  | [], _ => by simp [segment, breakAtSub]
  | w :: ws, h => by
    have hw : subWords.contains w = false := h w (List.mem_cons_self ..)
    have ih := breakAtSub_segment_none ws (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hk : isKw w = true
    · rw [segment_kw hk, breakAtSub, hw]; simp only [Bool.false_eq_true, ↓reduceIte, ih]; rfl
    · rw [segment, if_neg hk]
      cases hs : segment ws with
      | nil => rfl
      | cons s rest =>
        rw [hs] at ih
        cases s with
        | kw j => show breakAtSub (.name [w] :: .kw j :: rest) = none; rw [breakAtSub, ih]; rfl
        | name n =>
          show breakAtSub (.name (w :: n) :: rest) = none
          rw [breakAtSub] at ih ⊢
          cases hb : breakAtSub rest
          · rfl
          · rw [hb] at ih; exact absurd ih (by simp)

theorem RelW.not_sub (r : RelW) : subWords.contains r.word = false := by cases r <;> decide

theorem mod_sub_disjoint : modalWords.all (fun w => !subWords.contains w) = true := by decide

theorem aux_sub_disjoint : auxWords.all (fun w => !subWords.contains w) = true := by decide

theorem AuxW.not_sub (a : AuxW) : subWords.contains a.w = false := by
  have h := aux_sub_disjoint; rw [List.all_eq_true] at h
  have := h a.w (List.contains_iff_mem.mp a.ok)
  cases hs : subWords.contains a.w
  · rfl
  · rw [hs] at this; exact absurd this (by decide)

private theorem ns_not : subWords.contains "not" = false := by decide

theorem ModW.not_sub (m : ModW) : subWords.contains m.w = false := by
  have h := mod_sub_disjoint; rw [List.all_eq_true] at h
  have := h m.w (List.contains_iff_mem.mp m.ok)
  cases hs : subWords.contains m.w
  · rfl
  · rw [hs] at this; exact absurd this (by decide)

private theorem ns_holds : subWords.contains "holds" = false := by decide
private theorem ns_never : subWords.contains "never" = false := by decide
private theorem ns_must : subWords.contains "must" = false := by decide
private theorem ns_every : subWords.contains "every" = false := by decide
private theorem ns_no : subWords.contains "no" = false := by decide
private theorem ns_if : subWords.contains "if" = false := by decide
private theorem ns_and : subWords.contains "and" = false := by decide
private theorem ns_only : subWords.contains "only" = false := by decide

theorem segsC_noSub (c : Clause) : (segsC c).all noSubSeg = true := by
  cases c <;> simp only [segsC, List.all_cons, List.all_nil, noSubSeg, Verb.not_sub,
    RelW.not_sub, ModW.not_sub, AuxW.not_sub, ns_not, ns_holds, ns_never, ns_must, ns_every, ns_no, Bool.not_false, Bool.and_self,
    Bool.and_true, Bool.true_and]

theorem Name.noSub (x : Name) : ∀ w ∈ x.words, subWords.contains w = false := by
  intro w hw
  have hok := x.ok; rw [List.all_eq_true] at hok
  have h1 := isKw_false_of_okWord (hok w hw)
  cases h : subWords.contains w
  · rfl
  · have hg := sub_in_grammar; rw [List.all_eq_true] at hg
    have hgw := hg w (List.contains_iff_mem.mp h)
    rw [isKw, hgw, Bool.true_or] at h1
    exact absurd h1 (by decide)

theorem renderC_noSub (c : Clause) : ∀ w ∈ renderC c, subWords.contains w = false := by
  cases c <;> simp only [renderC, List.forall_mem_append, List.forall_mem_cons] <;>
    (repeat' constructor) <;>
    first
    | exact Name.noSub _
    | exact Verb.not_sub _
    | exact RelW.not_sub _
    | exact ModW.not_sub _
    | exact AuxW.not_sub _
    | exact ns_not
    | exact ns_holds | exact ns_never | exact ns_must | exact ns_every | exact ns_no
    | (intro w hw; cases hw)

theorem render_noSub (s : Sentence) (hs : s.isSub = false) :
    ∀ w ∈ render s, subWords.contains w = false := by
  cases s with
  | sub k c1 c2 => simp [Sentence.isSub] at hs
  | _ =>
    simp only [render, List.forall_mem_append, List.forall_mem_cons] <;>
      (repeat' constructor) <;>
      first
      | exact renderC_noSub _
      | exact ns_if | exact ns_and | exact ns_only

/-- A fronted conditional "if C2 then C1" is a second wording of "C1 if C2". -/
def parseCoreF (segs : List Seg) : Option Sentence :=
  match segs with
  | .kw "if" :: rest =>
    match breakAt "then" rest with
    | some (c2, c1) => do pure (.suff (← parseClause c1) (← parseClause c2))
    | none => none
  | _ => parseCore segs

theorem parseCoreF_eq (segs : List Seg) (h : ∀ r, segs ≠ .kw "if" :: r) :
    parseCoreF segs = parseCore segs := by
  unfold parseCoreF
  split
  next rest => exact absurd rfl (h rest)
  next => rfl

/-- A fronted subordinate clause "sub C2 then C1" is a second wording of "C1 sub C2". -/
def parseSentence (segs : List Seg) : Option Sentence :=
  match breakAtSub segs with
  | some ([], k, r) =>
    match breakAt "then" r with
    | some (c2, c1) => do pure (.sub (← mkSub k) (← parseClause c1) (← parseClause c2))
    | none => none
  | some (l, k, r) => do pure (.sub (← mkSub k) (← parseClause l) (← parseClause r))
  | none => parseCoreF segs

/-- A sentence is a list of words (no punctuation; the page adds the capital
    letter and the full stop). -/
def parse (ws : List String) : Option Sentence := parseSentence (segment ws)

/-! ## § 6  Round-trip fidelity -/

/-- Connectives never occur inside a rendered clause. -/
theorem segsC_no_conn (c : Clause) (k : String)
    (hk : k = "if" ∨ k = "and" ∨ k = "only") : ∀ s ∈ segsC c, s ≠ .kw k := by
  have hg : grammarWords.contains k = true := by
    rcases hk with h | h | h <;> subst h <;> decide
  have hv : ∀ v : Verb, v.v ≠ k := fun v => v.ne_grammar k hg
  have hr : ∀ r : RelW, r.word ≠ k := by
    intro r; cases r <;> rcases hk with h | h | h <;> subst h <;> decide
  have hm : ∀ m : ModW, m.w ≠ k := by
    intro m; apply m.ne_of_not_mem; rcases hk with h | h | h <;> subst h <;> decide
  have ha : ∀ a : AuxW, a.w ≠ k := by
    intro a; apply a.ne_of_not_mem; rcases hk with h | h | h <;> subst h <;> decide
  rcases hk with h | h | h <;> subst h <;>
    cases c <;> simp [segsC] <;> (try intro h') <;> (try exact hv _ h') <;>
    (try simp_all) <;> (try exact absurd (Eq.symm ‹_›) (hv _)) <;> (try exact absurd (Eq.symm ‹_›) (hr _)) <;> (try exact absurd (Eq.symm ‹_›) (hm _)) <;> (try exact absurd ‹_› (hm _))
    <;> (try exact absurd (Eq.symm ‹_›) (ha _)) <;> (try exact absurd ‹_› (ha _))

theorem segsC_reverse_head (c : Clause) :
    ∀ rl, (segsC c).reverse ≠ .kw "only" :: rl := by
  have hv : ∀ v : Verb, v.v ≠ "only" := fun v => v.ne_grammar "only" (by decide)
  intro rl
  cases c <;> simp [segsC] <;> (try intro h) <;> (try exact hv _ h) <;> simp_all

theorem segsC_head_not_and (c : Clause) :
    ∀ r, segsC c ≠ .kw "and" :: .kw "only" :: .kw "if" :: r := by
  intro r; cases c <;> simp [segsC]

private theorem kw_if : isKw "if" = true := by decide
private theorem kw_only : isKw "only" = true := by decide
private theorem kw_and : isKw "and" = true := by decide

/-- **Round-trip fidelity** for the prose grammar: every sentence it admits
    parses back to itself. General proof over all sentences. -/
theorem core_render (s : Sentence) (hs : s.isSub = false) : parseCore (segment (render s)) = some s := by
  cases s with
  | sub k c1 c2 => simp [Sentence.isSub] at hs
  | assert c =>
    have h1 := breakAt_none "if" (segsC c) (segsC_no_conn c "if" (by simp))
    have h2 := breakAt_none "and" (segsC c) (segsC_no_conn c "and" (by simp))
    simp [render, segment_renderC, parseCore, h1, h2, parseClause_segsC]
  | suff c1 c2 =>
    have hb := breakAt_append "if" (segsC c2) (segsC c1) (segsC_no_conn c1 "if" (by simp))
    have hr := segsC_reverse_head c1
    have hh := segsC_head_not_and c2
    simp only [render, segment_append_kw kw_if, segment_renderC, parseCore, hb]
    unfold parseIfTail
    split
    next r' h => exact absurd h (hh r')
    next =>
      split
      next rl h => exact absurd h (hr rl)
      next => simp [parseClause_segsC]
  | nec c1 c2 =>
    have hseg : segment (renderC c1 ++ "only" :: "if" :: renderC c2)
        = segsC c1 ++ [.kw "only"] ++ .kw "if" :: segsC c2 := by
      rw [segment_append_kw kw_only, segment_kw kw_if, segment_renderC, segment_renderC]; simp
    have hno : ∀ s ∈ segsC c1 ++ [.kw "only"], s ≠ .kw "if" := by
      intro s hs; simp at hs
      rcases hs with hs | hs
      · exact segsC_no_conn c1 "if" (by simp) s hs
      · subst hs; simp
    have hb := breakAt_append "if" (segsC c2) _ hno
    have hh := segsC_head_not_and c2
    simp only [render, hseg, parseCore, hb]
    unfold parseIfTail
    split
    next r' h => exact absurd h (hh r')
    next => simp [List.reverse_append, parseClause_segsC]
  | iff c1 c2 =>
    have hseg : segment (renderC c1 ++ "if" :: "and" :: "only" :: "if" :: renderC c2)
        = segsC c1 ++ .kw "if" :: .kw "and" :: .kw "only" :: .kw "if" :: segsC c2 := by
      rw [segment_append_kw kw_if, segment_kw kw_and, segment_kw kw_only, segment_kw kw_if,
        segment_renderC, segment_renderC]
    have hb := breakAt_append "if" (.kw "and" :: .kw "only" :: .kw "if" :: segsC c2) (segsC c1)
      (segsC_no_conn c1 "if" (by simp))
    simp [render, hseg, parseCore, hb, parseIfTail, parseClause_segsC]
  | conj c1 c2 =>
    have hseg : segment (renderC c1 ++ "and" :: renderC c2) = segsC c1 ++ .kw "and" :: segsC c2 := by
      rw [segment_append_kw kw_and, segment_renderC, segment_renderC]
    have hnoif : ∀ s ∈ segsC c1 ++ .kw "and" :: segsC c2, s ≠ .kw "if" := by
      intro s hs; simp at hs
      rcases hs with hs | hs | hs
      · exact segsC_no_conn c1 "if" (by simp) s hs
      · subst hs; simp
      · exact segsC_no_conn c2 "if" (by simp) s hs
    have h1 := breakAt_none "if" _ hnoif
    have hb := breakAt_append "and" (segsC c2) (segsC c1) (segsC_no_conn c1 "and" (by simp))
    simp [render, hseg, parseCore, h1, hb, parseClause_segsC]


/-- **Round-trip fidelity** for the prose grammar: every sentence it admits
    parses back to itself. General proof over all sentences. -/
theorem segsC_ne_nil (c : Clause) : segsC c ≠ [] := by cases c <;> simp [segsC]

theorem segsC_head_not_if (c : Clause) (t : List Seg) : ∀ r, segsC c ++ t ≠ .kw "if" :: r := by
  intro r; cases c <;> simp [segsC]

private theorem kw_if' : isKw "if" = true := by decide
private theorem kw_only' : isKw "only" = true := by decide
private theorem kw_and' : isKw "and" = true := by decide

/-- The segments of a rendered sentence without a subordinator start with
    the segments of its first clause. -/
theorem segment_render_head (s : Sentence) (hs : s.isSub = false) :
    ∀ r, segment (render s) ≠ .kw "if" :: r := by
  cases s with
  | assert c => rw [render, segment_renderC]; simpa using segsC_head_not_if c []
  | suff c1 c2 =>
    rw [render, segment_append_kw kw_if', segment_renderC]; exact segsC_head_not_if c1 _
  | nec c1 c2 =>
    rw [render, segment_append_kw (by decide : isKw "only" = true), segment_renderC]
    exact segsC_head_not_if c1 _
  | iff c1 c2 =>
    rw [render, segment_append_kw kw_if', segment_renderC]; exact segsC_head_not_if c1 _
  | conj c1 c2 =>
    rw [render, segment_append_kw kw_and', segment_renderC]; exact segsC_head_not_if c1 _
  | sub k c1 c2 => simp [Sentence.isSub] at hs

theorem parse_render (s : Sentence) : parse (render s) = some s := by
  cases hs : s.isSub with
  | false =>
    rw [parse, parseSentence, breakAtSub_segment_none _ (render_noSub s hs)]
    simp only
    rw [parseCoreF_eq _ (segment_render_head s hs)]
    exact core_render s hs
  | true =>
    cases s with
    | sub k c1 c2 =>
      have hseg : segment (renderC c1 ++ k.w :: renderC c2) = segsC c1 ++ .kw k.w :: segsC c2 := by
        rw [segment_append_kw k.kw, segment_renderC, segment_renderC]
      have hb := breakAtSub_append (segsC c2) (segsC c1) (segsC_noSub c1) k.ok
      have hne := segsC_ne_nil c1
      obtain ⟨s0, t0, hc⟩ : ∃ s0 t0, segsC c1 = s0 :: t0 := by
        cases h : segsC c1 with
        | nil => exact absurd h hne
        | cons a b => exact ⟨a, b, rfl⟩
      simp only [parse, render, hseg, parseSentence]
      rw [hb, hc]
      simp only
      rw [← hc]; simp [mkSub_w, parseClause_segsC]
    | _ => simp [Sentence.isSub] at hs

/-! ## § 7  Lowering to Lean propositions -/

def Name.key (x : Name) : String := " ".intercalate x.words

/-- What the vocabulary means: relations named by verbs, atoms, and a
    deontic operator for obligations. -/
structure Env where
  rel  : String → String → String → Prop
  atom : String → Prop
  must : Prop → Prop
  /-- An uninterpreted link named by a subordinator (while, after, before,
      since, once, until): the formalisation boundary for time and cause. -/
  link : String → Prop → Prop → Prop
  /-- A modal operator named by its word (can, may, should, will, ...). -/
  modal : String → Prop → Prop

/-- "cannot" is not-can; every other modal word names its own operator. -/
def modalMeaning (w : String) (env : Env) (p : Prop) : Prop :=
  if w = "cannot" then ¬ env.modal "can" p else env.modal w p

def lowerC (env : Env) : Clause → Prop
  | .atom x      => env.atom x.key
  | .intrans v x => env.rel v.v x.key ""
  | .rel v x y   => env.rel v.v x.key y.key
  | .neg v x y   => ¬ env.rel v.v x.key y.key
  | .must v x y  => env.must (env.rel v.v x.key y.key)
  | .every x v y => ∀ e, env.rel "is" e x.key → env.rel v.v e y.key
  | .no x v y    => ∀ e, env.rel "is" e x.key → ¬ env.rel v.v e y.key
  | .relS x _ rv ry v y => env.rel rv.v x.key ry.key ∧ env.rel v.v x.key y.key
  | .everyRel x _ rv ry v y => ∀ e, env.rel "is" e x.key → env.rel rv.v e ry.key → env.rel v.v e y.key
  | .noRel x _ rv ry v y => ∀ e, env.rel "is" e x.key → env.rel rv.v e ry.key → ¬ env.rel v.v e y.key
  | .relO v x y _ rv rz => env.rel v.v x.key y.key ∧ env.rel rv.v y.key rz.key
  | .modal m v x y => modalMeaning m.w env (env.rel v.v x.key y.key)
  | .modalI m v x => modalMeaning m.w env (env.rel v.v x.key "")
  | .negDo _ v x y => ¬ env.rel v.v x.key y.key
  | .negDoI _ v x => ¬ env.rel v.v x.key ""
  | .negV v x y => ¬ env.rel v.v x.key y.key
  | .modalNeg m v x y => modalMeaning m.w env (¬ env.rel v.v x.key y.key)
  | .relSI x _ rv v y => env.rel rv.v x.key "" ∧ env.rel v.v x.key y.key
  | .everyRelI x _ rv v y => ∀ e, env.rel "is" e x.key → env.rel rv.v e "" → env.rel v.v e y.key
  | .noRelI x _ rv v y => ∀ e, env.rel "is" e x.key → env.rel rv.v e "" → ¬ env.rel v.v e y.key
  | .relOI v x y _ rv => env.rel v.v x.key y.key ∧ env.rel rv.v y.key ""
  | .relOG v x y _ z rv => env.rel v.v x.key y.key ∧ env.rel rv.v z.key y.key
  | .relSG x _ z rv v y => env.rel rv.v z.key x.key ∧ env.rel v.v x.key y.key
  | .relSM x _ m rv ry v y => modalMeaning m.w env (env.rel rv.v x.key ry.key) ∧ env.rel v.v x.key y.key
  | .relOM v x y _ m rv rz => env.rel v.v x.key y.key ∧ modalMeaning m.w env (env.rel rv.v y.key rz.key)

/-- The declared meaning of "P sub Q": although/though assert both; when/whenever
    read Q as a condition for P; whether asserts P and links Q without asserting
    it; the rest assert both plus their named link. -/
def subMeaning (w : String) (env : Env) (p q : Prop) : Prop :=
  if w = "although" ∨ w = "though" then p ∧ q
  else if w = "when" ∨ w = "whenever" then q → p
  else if w = "whether" then p ∧ env.link w p q
  else p ∧ q ∧ env.link w p q

def lower (env : Env) : Sentence → Prop
  | .assert c   => lowerC env c
  | .suff c1 c2 => lowerC env c2 → lowerC env c1
  | .nec c1 c2  => lowerC env c1 → lowerC env c2
  | .iff c1 c2  => lowerC env c1 ↔ lowerC env c2
  | .conj c1 c2 => lowerC env c1 ∧ lowerC env c2
  | .sub k c1 c2 => subMeaning k.w env (lowerC env c1) (lowerC env c2)

/-- The biconditional is exactly the necessary and the sufficient condition
    together, for any clauses. -/
theorem iff_is_nec_and_suff (env : Env) (c1 c2 : Clause) :
    lower env (.iff c1 c2) ↔ (lower env (.nec c1 c2) ∧ lower env (.suff c1 c2)) := by
  simp only [lower]; exact ⟨fun h => ⟨h.mp, h.mpr⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- "No X v Y" is "every X v Y" with the verb negated, so a prohibition over
    a kind and a universal over the same kind cannot both hold of an
    inhabited kind. -/
theorem no_and_every_exclusive (env : Env) (x y : Name) (v : Verb) (e : String)
    (he : env.rel "is" e x.key) :
    ¬ (lowerC env (.no x v y) ∧ lowerC env (.every x v y)) := by
  rintro ⟨hn, hev⟩; exact hn e he (hev e he)

/-! ## § 8  The Lean meaning as text (generated from the same IR) -/

def q (x : Name) : String := "\"" ++ x.key ++ "\""

def meaningC : Clause → String
  | .atom x      => s!"holds {q x}"
  | .intrans v x => s!"{v.v} {q x}"
  | .rel v x y   => s!"{v.v} {q x} {q y}"
  | .neg v x y   => s!"¬ {v.v} {q x} {q y}"
  | .must v x y  => s!"must ({v.v} {q x} {q y})"
  | .every x v y => s!"∀ e, is e {q x} → {v.v} e {q y}"
  | .no x v y    => s!"∀ e, is e {q x} → ¬ {v.v} e {q y}"
  | .relS x _ rv ry v y => s!"{rv.v} {q x} {q ry} ∧ {v.v} {q x} {q y}"
  | .everyRel x _ rv ry v y => s!"∀ e, is e {q x} → {rv.v} e {q ry} → {v.v} e {q y}"
  | .noRel x _ rv ry v y => s!"∀ e, is e {q x} → {rv.v} e {q ry} → ¬ {v.v} e {q y}"
  | .relO v x y _ rv rz => s!"{v.v} {q x} {q y} ∧ {rv.v} {q y} {q rz}"
  | .modal m v x y => (if m.w = "cannot" then "¬ can" else m.w) ++ s!" ({v.v} {q x} {q y})"
  | .modalI m v x => (if m.w = "cannot" then "¬ can" else m.w) ++ s!" ({v.v} {q x})"
  | .negDo _ v x y | .negV v x y => s!"¬ {v.v} {q x} {q y}"
  | .negDoI _ v x => s!"¬ {v.v} {q x}"
  | .modalNeg m v x y => (if m.w = "cannot" then "¬ can" else m.w) ++ s!" (¬ {v.v} {q x} {q y})"
  | .relSI x _ rv v y => s!"{rv.v} {q x} ∧ {v.v} {q x} {q y}"
  | .everyRelI x _ rv v y => s!"∀ e, is e {q x} → {rv.v} e → {v.v} e {q y}"
  | .noRelI x _ rv v y => s!"∀ e, is e {q x} → {rv.v} e → ¬ {v.v} e {q y}"
  | .relOI v x y _ rv => s!"{v.v} {q x} {q y} ∧ {rv.v} {q y}"
  | .relOG v x y _ z rv => s!"{v.v} {q x} {q y} ∧ {rv.v} {q z} {q y}"
  | .relSG x _ z rv v y => s!"{rv.v} {q z} {q x} ∧ {v.v} {q x} {q y}"
  | .relSM x _ m rv ry v y => s!"{m.w} ({rv.v} {q x} {q ry}) ∧ {v.v} {q x} {q y}"
  | .relOM v x y _ m rv rz => s!"{v.v} {q x} {q y} ∧ {m.w} ({rv.v} {q y} {q rz})"

def meaning : Sentence → String
  | .assert c   => meaningC c
  | .suff c1 c2 => s!"({meaningC c2}) → ({meaningC c1})"
  | .nec c1 c2  => s!"({meaningC c1}) → ({meaningC c2})"
  | .iff c1 c2  => s!"({meaningC c1}) ↔ ({meaningC c2})"
  | .conj c1 c2 => s!"({meaningC c1}) ∧ ({meaningC c2})"
  | .sub k c1 c2 =>
    if k.w = "although" ∨ k.w = "though" then s!"({meaningC c1}) ∧ ({meaningC c2})"
    else if k.w = "when" ∨ k.w = "whenever" then s!"({meaningC c2}) → ({meaningC c1})"
    else if k.w = "whether" then s!"({meaningC c1}) ∧ whether({meaningC c2})"
    else s!"({meaningC c1}) ∧ ({meaningC c2}) ∧ {k.w}(…)"

def kind : Sentence → String
  | .assert (.every ..) => "universal"
  | .assert (.no ..) => "prohibition over a kind"
  | .assert (.everyRel ..) => "universal with a relative clause"
  | .assert (.noRel ..) => "prohibition over a kind with a relative clause"
  | .assert (.everyRelI ..) => "universal with a relative clause"
  | .assert (.noRelI ..) => "prohibition over a kind with a relative clause"
  | .assert (.neg ..) => "negation"
  | .assert (.must ..) => "obligation"
  | .assert _ => "assertion"
  | .suff .. => "sufficient condition"
  | .nec .. => "necessary condition"
  | .iff .. => "if and only if"
  | .conj .. => "conjunction"
  | .sub k .. => "subordinate clause (" ++ k.w ++ ")"

/-- Names used in a sentence (for the lexicon check). -/
def namesC : Clause → List Name
  | .atom x | .intrans _ x => [x]
  | .rel _ x y | .neg _ x y | .must _ x y | .every x _ y | .no x _ y => [x, y]
  | .relS x _ _ ry _ y | .everyRel x _ _ ry _ y | .noRel x _ _ ry _ y => [x, ry, y]
  | .relO _ x y _ _ rz => [x, y, rz]
  | .modal _ _ x y | .negDo _ _ x y | .negV _ x y | .modalNeg _ _ x y => [x, y]
  | .modalI _ _ x | .negDoI _ _ x => [x]
  | .relSI x _ _ _ y | .everyRelI x _ _ _ y | .noRelI x _ _ _ y | .relOI _ x y _ _ => [x, y]
  | .relOG _ x y _ z _ | .relSG x _ z _ _ y => [x, y, z]
  | .relSM x _ _ _ ry _ y => [x, ry, y]
  | .relOM _ x y _ _ _ rz => [x, y, rz]

def names : Sentence → List Name
  | .assert c => namesC c
  | .suff a b | .nec a b | .iff a b | .conj a b | .sub _ a b => namesC a ++ namesC b

end Formalisers.LangLib.Prose
