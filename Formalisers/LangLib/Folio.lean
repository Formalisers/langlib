/-
  Formalisers.LangLib.Folio — the on-demand FOLIO check for every term we define.

  The design rule (30/11/2026):
    "whenever we define something in langlib we ask ourselves if it exists in
     FOLIO and if so, we check that our definition is the same, if not we can
     say 'relates to' but not 'is exactly the same as' FOLIO identifier,
     because FOLIO is likely to be too hand wavy to ever match langlib".

  FOLIO (Federated Open Legal Information Ontology, alea-institute/FOLIO,
  CC BY 4.0) gives names and stable identifiers, not meanings: its 18,327
  classes carry prose definitions only, with no disjointness or equivalence
  axioms (measured 30/11/2026 on commit e36f3f8e7e7e). So a link records a
  relation between OUR definition (a LeanLex entry, whose Lean anchor IS the
  definition) and a FOLIO identifier, never an import of FOLIO's meaning.

  The two relations use SKOS's names, since FOLIO is SKOS-annotated:
    relatedMatch  "relates to"; needs only the identifier and a one-line reason.
    exactMatch    "is exactly the same as"; cannot be written without an
                  ExactMatchCheck (who compared, when, FOLIO's definition text
                  verbatim, and why every case of each is a case of the other),
                  and only for a full (`iff`) definition: a partial, prototype
                  or primitive entry cannot be exactly the same as anything.

  Every term in the registry either has a link or an explicit "no FOLIO
  candidate" record with the lookup date. Terms that existed before 30/11/2026
  are listed in `legacyBaseline` and only warned about (by external tooling,
  not included here); a NEW term without a record fails the build
  (`new_terms_checked`).
-/
import Formalisers.LeanLex
import Formalisers.LeanLex.Pilot
import Formalisers.LeanLex.BlogTerms

namespace Formalisers.LangLib.Folio

open Formalisers.LeanLex

/-- The FOLIO identifier prefix (all FOLIO class IRIs start with it). -/
def folioPrefix : String := "https://folio.openlegalstandard.org/"

/-- The record that must exist before anything can be called exactly the same
    as a FOLIO class. -/
structure ExactMatchCheck where
  checkedBy : String
  /-- DD/MM/YYYY. -/
  checkedOn : String
  /-- FOLIO's skos:definition, verbatim, as compared. -/
  folioDefinition : String
  /-- Why every case of our definition is a case of FOLIO's, and the reverse. -/
  sameBecause : String
deriving Repr, DecidableEq

/-- "relates to" or "is exactly the same as". The exact form carries its check,
    so it cannot be stated without one. -/
inductive FolioRelation where
  | relatedMatch (reason : String)
  | exactMatch (check : ExactMatchCheck)
deriving Repr, DecidableEq

structure FolioLink where
  /-- The LeanLex entry id (our definition). -/
  entryId : String
  iri : String
  /-- FOLIO's rdfs:label, for readers. -/
  label : String
  relation : FolioRelation
deriving Repr, DecidableEq

/-- An explicit "no FOLIO candidate" record for a term. -/
structure NoCandidate where
  entryId : String
  /-- The queries run through folio_lookup.py. -/
  queries : List String
  /-- DD/MM/YYYY. -/
  lookedUpOn : String
deriving Repr, DecidableEq

/-! ## The registry: every dictionary of defined terms -/

def registry : List Entry := Pilot.dict.entries ++ BlogTerms.dict.entries

def registryIds : List String := registry.map (·.id)

/-- Terms that existed before the rule (30/11/2026): warned about, not failed. -/
def legacyBaseline : List String :=
  [ "entity", "parent-of", "female", "male", "human", "adult", "woman", "man", "girl",
    "mother", "father", "sibling", "grandparent", "aunt", "cousin", "idempotent", "game",
    "action", "principal", "tick", "check", "evidence-kind", "verifiable-trace",
    "vacuous-check", "alignment-margin", "warrant-narrowing", "staleness-window",
    "delegation-chain", "segregation-of-duties", "liveness-property", "negotiation-protocol" ]

/-! ## The records (first five, 30/11/2026, FOLIO commit e36f3f8e7e7e) -/

def links : List FolioLink :=
  [ { entryId := "principal", label := "Principal",
      iri := "https://folio.openlegalstandard.org/R91WteSiOiemLkdvKMPFwld",
      relation := .relatedMatch "FOLIO: a person superior to an agent, a role in a matter; ours: any person or agent identity that can hold a grant, a primitive" },
    { entryId := "evidence-kind", label := "Evidence",
      iri := "https://folio.openlegalstandard.org/R9HuNkpWm24qMFuntuug6RB",
      relation := .relatedMatch "FOLIO: material presented in a legal proceeding; ours: the exhaustive split of a compliance-trace item into proved, attested or judgement" },
    { entryId := "delegation-chain", label := "Actual Authority",
      iri := "https://folio.openlegalstandard.org/R75CU4y6IOx8zUQab8MfiBu",
      relation := .relatedMatch "FOLIO: power a principal gives an agent; ours: a chain of grants where each child is issued by its parent's holder, attenuates it and is shallower" },
    { entryId := "warrant-narrowing", label := "Permission",
      iri := "https://folio.openlegalstandard.org/RCurUksxnjgPwYWpCSq0xPI",
      relation := .relatedMatch "FOLIO: consent from an authority to act; ours: a summary may be acted on only if it narrows the authoritative grant" },
    { entryId := "negotiation-protocol", label := "Negotiation Sequence",
      iri := "https://folio.openlegalstandard.org/RCgV7EJVSCJGEILuJzCYEpz",
      relation := .relatedMatch "FOLIO: the sequential turns of a contract negotiation; ours: initial positions and rules, through bounded proposals, to agreement or fallback" } ]

def noCandidates : List NoCandidate :=
  [ { entryId := "segregation-of-duties", lookedUpOn := "30/11/2026",
      queries := ["segregation of duties", "separation of duties"] } ]

/-! ## The checks (decidable; proved by `decide` below) -/

def entryOf? (id : String) : Option Entry := registry.find? (·.id == id)

def nonEmpty (s : String) : Bool := !s.isEmpty

def relationOk (e : Entry) : FolioRelation → Bool
  | .relatedMatch reason => nonEmpty reason
  | .exactMatch c =>
      e.defKind == .iff && nonEmpty c.checkedBy && nonEmpty c.checkedOn &&
      nonEmpty c.folioDefinition && nonEmpty c.sameBecause

def linkOk (l : FolioLink) : Bool :=
  match entryOf? l.entryId with
  | none => false
  | some e => l.iri.startsWith folioPrefix && l.iri.length > folioPrefix.length &&
              nonEmpty l.label && relationOk e l.relation

def noCandidateOk (n : NoCandidate) : Bool :=
  registryIds.contains n.entryId && !n.queries.isEmpty && nonEmpty n.lookedUpOn

def recorded (id : String) : Bool :=
  links.any (·.entryId == id) || noCandidates.any (·.entryId == id)

/-- New terms (not in the baseline) without a link or a "no candidate" record. -/
def newUnrecorded : List String :=
  registryIds.filter (fun id => !legacyBaseline.contains id && !recorded id)

/-- Legacy terms still without a record: reported as warnings only. -/
def legacyUnrecorded : List String :=
  registryIds.filter (fun id => legacyBaseline.contains id && !recorded id)

theorem links_ok : links.all linkOk = true := by decide +kernel
theorem noCandidates_ok : noCandidates.all noCandidateOk = true := by decide +kernel
theorem new_terms_checked : newUnrecorded = [] := by decide +kernel
/-- A term has a link or a "no candidate" record, never both. -/
theorem link_xor_none : (links.map (·.entryId)).all (fun id => !noCandidates.any (·.entryId == id)) = true := by decide +kernel

/-- The guard works: an exactMatch on a primitive entry is rejected, and so is
    an exactMatch whose check is blank. -/
def badExactOnPrimitive : FolioLink :=
  { entryId := "principal", label := "Principal",
    iri := "https://folio.openlegalstandard.org/R91WteSiOiemLkdvKMPFwld",
    relation := FolioRelation.exactMatch
      { checkedBy := "reviewer", checkedOn := "30/11/2026",
        folioDefinition := "A person who is superior to an agent.", sameBecause := "same" } }

def badExactBlankCheck : FolioLink :=
  { entryId := "segregation-of-duties", label := "x",
    iri := "https://folio.openlegalstandard.org/Rx",
    relation := FolioRelation.exactMatch
      { checkedBy := "", checkedOn := "", folioDefinition := "", sameBecause := "" } }

theorem exact_on_primitive_rejected : linkOk badExactOnPrimitive = false := by decide +kernel
theorem exact_blank_check_rejected : linkOk badExactBlankCheck = false := by decide +kernel

end Formalisers.LangLib.Folio
