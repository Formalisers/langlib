/-
  Formalisers.LangLib.Article — "Lean-Ready English, in Lean-Ready English": the companion
  article, written only in utterances the narrative grammar accepts.

  This file is the single source. The page shows each utterance with the Lean
  meaning of its sentences and its discourse links, all generated from here.
  Headings are labels, not sentences. The page adds a capital letter, a comma
  after a lead connective, and a full stop; nothing else changes.

  One build check (`article_ok`, kernel `decide`) covers:
    1. every utterance parses (`parseUtt`);
    2. every word inside a noun phrase is in the core vocabulary (`coreNouns`);
    3. every "the X" resolves to an earlier "a X" / "an X", or to a declared global;
     "this sentence" and "that sentence" resolve to the current and previous sentence;
    4. every connective's edge is valid: it points to an earlier sentence, and
       each "for example" shares a verb with the general rule it hangs from;
    5. every section opens with an order or reason connective (first, then, so).
  `article_acyclic` follows from 4 by `Discourse.no_cycle`.
-/
import Formalisers.LangLib.Discourse

namespace Formalisers.LangLib.Article
open Formalisers.LangLib.Prose Formalisers.LangLib.Discourse Formalisers.LangLib.Lexicon

/-- Split on spaces, by structural recursion on characters (kernel-friendly). -/
def wordsAux : List Char → List Char → List String
  | [], acc => if acc.isEmpty then [] else [String.ofList acc.reverse]
  | c :: cs, acc =>
    if c = ' ' then (if acc.isEmpty then wordsAux cs [] else String.ofList acc.reverse :: wordsAux cs [])
    else wordsAux cs (c :: acc)

def words (s : String) : List String := wordsAux s.toList []

structure Section where
  title      : String
  utterances : List String

def article : List Section :=
  [ ⟨"What this page is",
    [ "first this page is a second version of an essay"
    , "every sentence on this page is a Lean-ready sentence"
    , "a build check reads each sentence on this page"
    , "the build check fails if one sentence is rejected"
    , "then the build check passed"
    , "each sentence has a Lean meaning beside it"
    , "you read the English and Lean reads the meaning"
    , "this version adds a narrative thread" ]⟩
  , ⟨"The problem",
    [ "first a language model reads a rule"
    , "then the language model guesses the meaning of the rule"
    , "so a wrong guess becomes a precise mistake"
    , "a precise mistake looks trustworthy but the precise mistake is still a mistake"
    , "so this page proposes a fix" ]⟩
  , ⟨"The idea",
    [ "first Lean is a proof assistant"
    , "a proof assistant checks each step of a proof"
    , "Lean-ready English is a controlled form of English"
    , "every Lean-ready sentence has one declared meaning"
    , "for example this sentence has one declared meaning"
    , "Mathlib is the library of mathematics for Lean"
    , "LangLib is like Mathlib for sentence patterns"
    , "the parser rejects an unknown pattern"
    , "so a rejected sentence never gets a meaning"
    , "no language model decides the meaning of a sentence"
    , "a person must approve each meaning" ]⟩
  , ⟨"How a sentence works",
    [ "first each sentence has a subject"
    , "then a verb follows the subject"
    , "then an object follows the verb"
    , "the lexicon lists each verb"
    , "a noun phrase never contains a verb"
    , "each noun phrase names one thing"
    , "each rendered meaning is a new sentence"
    , "then the parser reads the new sentence and the parser gives back the same meaning"
    , "the round-trip theorem proves that property for each sentence of the grammar" ]⟩
  , ⟨"A narrative thread",
    [ "then this version adds four connectives"
    , "a reason connective marks support"
    , "a contrast connective marks a contrast"
    , "an instance connective links an instance to a general rule"
    , "an order connective marks a sequence of steps"
    , "every connective keeps the meaning of each sentence"
    , "for example the reason connective keeps the meaning of each sentence"
    , "the discourse graph never contains a cycle because every link points to an earlier sentence"
    , "a named referent links two noun phrases"
    , "first an applicant introduces a referent"
    , "then the applicant names that referent" ]⟩
  , ⟨"Conditions",
    [ "first the applicant qualifies if the applicant was present for 183 days"
    , "that sentence states a sufficient condition"
    , "then the applicant qualifies only if the applicant was present for 183 days"
    , "that sentence states a necessary condition"
    , "these two sentences state different rules because Lean proves the difference"
    , "then the applicant qualifies if and only if the applicant was present for 183 days"
    , "that sentence states both conditions" ]⟩
  , ⟨"The correction",
    [ "so an earlier essay needs a correction"
    , "the earlier essay tested a legal translator"
    , "the earlier essay treated five wordings as one rule"
    , "the main essay quotes the five wordings"
    , "wording one states a sufficient condition but wording three states a necessary condition"
    , "wording two grants a power to an authority"
    , "the parser rejects wording three as written"
    , "every rejected wording lacks a declared meaning"
    , "for example wording three lacks a declared meaning"
    , "the word unless lacks a definition" ]⟩
  , ⟨"Real requirements",
    [ "then three real requirements were restated in Lean-ready English"
    , "these requirements have fourteen criteria"
    , "ten criteria parse but four criteria fail"
    , "every failure names a missing pattern"
    , "for example one failure names a measured threshold"
    , "so these missing patterns are next" ]⟩
  , ⟨"Limits",
    [ "first LangLib gives each sentence one meaning"
    , "LangLib never checks the intent of the author"
    , "so a person must approve the choice of words"
    , "the grammar is small"
    , "the grammar covers simple sentences but a complex sentence needs a new pattern"
    , "every new pattern needs a theorem" ]⟩
  , ⟨"This page",
    [ "then this page is a test of the idea on real readers"
    , "the idea is practical if real readers follow this page" ]⟩ ]

def allUtterances : List String := article.flatMap (·.utterances)

/-! ## Referents -/

def joinW (ws : List String) : String := " ".intercalate ws

/-- Resolve the noun phrases of one sentence. Returns the (words, key) pairs,
    the updated referent stack and counter, or none if a "the X" cannot be
    resolved. -/
def resolveNames (cur : Nat) (refs : List (List String × String)) (n : Nat) :
    List Name → Option (List (List String × String) × List (List String × String) × Nat)
  | [] => some ([], refs, n)
  | x :: xs =>
    -- demonstratives over sentences: "this sentence" is the current one,
    -- "that sentence" the one before it
    if x.words = ["this", "sentence"] then
      (resolveNames cur refs n xs).map (fun (ks, r, m) => ((x.words, "sentence " ++ toString cur) :: ks, r, m))
    else if x.words = ["that", "sentence"] then
      if cur = 0 then none else
      (resolveNames cur refs n xs).map (fun (ks, r, m) => ((x.words, "sentence " ++ toString (cur - 1)) :: ks, r, m))
    else
    match x.words with
    | det :: rest =>
      if det = "a" ∨ det = "an" then
        let key := joinW rest ++ "#" ++ toString n
        (resolveNames cur ((rest, key) :: refs) (n + 1) xs).map
          (fun (ks, r, m) => ((x.words, key) :: ks, r, m))
      else if det = "the" then
        match refs.find? (fun p => p.1 = rest) with
        | some p => (resolveNames cur refs n xs).map (fun (ks, r, m) => ((x.words, p.2) :: ks, r, m))
        | none =>
          if globals.contains x.words then
            (resolveNames cur refs n xs).map (fun (ks, r, m) => ((x.words, joinW x.words) :: ks, r, m))
          else none
      else (resolveNames cur refs n xs).map (fun (ks, r, m) => ((x.words, joinW x.words) :: ks, r, m))
    | [] => none

/-! ## The article as data -/

/-- A sentence of the article with its id and the utterance it came from. -/
structure Item where
  id    : Nat
  utt   : Nat
  lead  : Lead
  sent  : Sentence
  keys  : List (List String × String)

def kindIsGeneral : Sentence → Bool
  | .assert (.every ..) | .assert (.no ..) | .assert (.everyRel ..) | .assert (.noRel ..)
  | .assert (.everyRelI ..) | .assert (.noRelI ..)
  | .suff .. | .nec .. | .iff .. => true
  | _ => false

def verbsC : Clause → List String
  | .atom _ => []
  | .intrans v _ | .rel v _ _ | .neg v _ _ | .must v _ _ | .every _ v _ | .no _ v _ => [v.v]
  | .relS _ _ rv _ v _ | .everyRel _ _ rv _ v _ | .noRel _ _ rv _ v _ | .relO v _ _ _ rv _ => [rv.v, v.v]
  | .modal _ v _ _ | .modalI _ v _ | .negDo _ v _ _ | .negDoI _ v _ | .negV v _ _ | .modalNeg _ v _ _ => [v.v]
  | .relSI _ _ rv v _ | .everyRelI _ _ rv v _ | .noRelI _ _ rv v _ | .relOI v _ _ _ rv => [rv.v, v.v]
  | .relOG v _ _ _ _ rv | .relSG _ _ _ rv v _ => [rv.v, v.v]
  | .relSM _ _ _ rv _ v _ | .relOM v _ _ _ _ rv _ => [rv.v, v.v]

def verbsS : Sentence → List String
  | .assert c => verbsC c
  | .suff a b | .nec a b | .iff a b | .conj a b | .sub _ a b => verbsC a ++ verbsC b

/-- Build all items, or none if any utterance fails to parse or resolve. -/
def buildItems : Nat → Nat → List (List String × String) → Nat → List String → Option (List Item)
  | _, _, _, _, [] => some []
  | id, u, refs, n, s :: rest =>
    match parseUtt (words s) with
    | none => none
    | some utt =>
      let rec go (id : Nat) (refs : List (List String × String)) (n : Nat) :
          List Sentence → Option (List Item × Nat × List (List String × String) × Nat)
        | [] => some ([], id, refs, n)
        | st :: sts =>
          match resolveNames id refs n (names st) with
          | none => none
          | some (ks, refs', n') =>
            (go (id + 1) refs' n' sts).map
              (fun (its, id', r, m) => (⟨id, u, utt.lead, st, ks⟩ :: its, id', r, m))
      match go id refs n (sentences utt.body) with
      | none => none
      | some (its, id', refs', n') =>
        (buildItems id' (u + 1) refs' n' rest).map (its ++ ·)

def items : Option (List Item) := buildItems 0 0 [] 0 allUtterances

/-- The discourse edges, computed from leads and joiners. -/
def edgesOf (its : List Item) : Option (List Edge) :=
  its.foldlM (init := []) fun acc it =>
    let prevSameUtt := its.find? (fun j => j.utt = it.utt ∧ j.id + 1 = it.id)
    let firstOfUtt := prevSameUtt.isNone
    -- joiner edge: the second sentence of a "because" / "but" utterance
    let joiner : Option (List Edge) :=
      match prevSameUtt with
      | some j =>
        let body := allUtterances.getD it.utt ""
        if (words body).contains "because" then some [⟨it.id, j.id, .support⟩]
        else some [⟨it.id, j.id, .contrast⟩]
      | none => some []
    -- lead edge: only on the first sentence of an utterance
    let leadE : Option (List Edge) :=
      if !firstOfUtt then some []
      else match it.lead with
        | .next => if it.id = 0 then none else some [⟨it.id, it.id - 1, .sequence⟩]
        | .so => if it.id = 0 then none else some [⟨it.id, it.id - 1, .consequence⟩]
        | .forExample =>
          match (its.filter (fun j => j.id < it.id ∧ kindIsGeneral j.sent)).getLast? with
          | some r =>
            if (verbsS it.sent).any (fun v => (verbsS r.sent).contains v)
            then some [⟨it.id, r.id, .instance⟩] else none
          | none => none
        | _ => some []
    do pure (acc ++ (← joiner) ++ (← leadE))

def lexiconOk (its : List Item) : Bool :=
  its.all fun it => (names it.sent).all (fun x => x.words.all (fun w => coreNouns.contains w))

def openersOk : Bool :=
  article.all fun sec =>
    match sec.utterances.head? with
    | some s => match words s with
      | "first" :: _ | "then" :: _ | "so" :: _ => true
      | _ => false
    | none => false

def articleEdges : List Edge := ((items.bind edgesOf).getD [])

def articleOk : Bool :=
  match items with
  | none => false
  | some its =>
    lexiconOk its && openersOk &&
    (match edgesOf its with
     | none => false
     | some es => es.all (fun e => e.tgt < e.src))

/-- The whole build check, in the kernel. -/
theorem article_ok : articleOk = true := by decide +kernel

theorem article_edges_decrease : ∀ e ∈ articleEdges, e.tgt < e.src := by
  have h := article_ok
  unfold articleOk at h
  unfold articleEdges
  cases hi : items with
  | none => simp [hi] at h
  | some its =>
    simp only [hi] at h
    cases he : edgesOf its with
    | none => simp [he] at h
    | some es =>
      simp only [he, Bool.and_eq_true] at h
      intro e hmem
      simp only [Option.bind, he, Option.getD] at hmem
      have := h.2; rw [List.all_eq_true] at this
      exact of_decide_eq_true (this e hmem)

/-- The discourse graph of the article has no cycle. -/
theorem article_acyclic (a : Nat) : ¬ Reach articleEdges a a :=
  no_cycle articleEdges article_edges_decrease a

/-! ## The page's own claim: "Lean proves the difference" -/

def theApplicant : Name := ⟨["the", "applicant"], by simp, by decide +kernel⟩
def presentFor183 : Name := ⟨["present", "for", "183", "days"], by simp, by decide +kernel⟩
def qualifiesC : Clause := .intrans ⟨"qualifies", by decide +kernel⟩ theApplicant
def presentC : Clause := .rel ⟨"was", by decide +kernel⟩ theApplicant presentFor183

theorem parses_as_suff :
    parseUtt (words "first the applicant qualifies if the applicant was present for 183 days")
      = some ⟨.first, .one (.suff qualifiesC presentC)⟩ := by decide +kernel

theorem parses_as_nec :
    parseUtt (words "then the applicant qualifies only if the applicant was present for 183 days")
      = some ⟨.next, .one (.nec qualifiesC presentC)⟩ := by decide +kernel

/-- The two sentences on the page mean different things: there is a world
    where the "only if" sentence holds and the "if" sentence fails. -/
theorem page_if_ne_only_if : ∃ env : Env,
    lower env (.nec qualifiesC presentC) ∧ ¬ lower env (.suff qualifiesC presentC) := by
  refine ⟨⟨fun v _ _ => v = "was", fun _ => True, id, fun _ _ _ => True, fun _ p => p⟩, ?_, ?_⟩
  · intro h; simp [lowerC, qualifiesC] at h
  · intro h; simp [lower, lowerC, qualifiesC, presentC] at h

end Formalisers.LangLib.Article
