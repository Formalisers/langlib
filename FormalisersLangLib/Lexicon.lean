/-
  Formalisers.LangLib.Lexicon — the declared vocabulary of the parallel article.

  Verbs are grammar: a noun phrase can never contain one, which is what makes
  sentence segmentation deterministic. Noun words are the controlled
  vocabulary in the ASD-STE100 sense: every word used inside a noun phrase of
  the article must be listed here, or the build fails.
-/
namespace Formalisers.LangLib.Lexicon

/-- Words the prose grammar uses as connectives and operators. -/
def grammarWords : List String :=
  ["holds", "if", "only", "and", "never", "must", "every", "no",
   -- discourse connectives (Formalisers.LangLib.Discourse); never inside a noun phrase
   "first", "then", "so", "because", "but", "example",
   -- relative pronouns (coverage round 1: relative clauses)
   "who", "which",
   -- subordinators (coverage round 2: subordinate clauses, after the main clause)
   "when", "whenever", "although", "though", "while", "after", "before", "since",
   "once", "until", "where", "whereas", "whether",
   -- modal verbs (coverage round 3)
   "can", "cannot", "may", "should", "will", "would", "could", "might",
   -- negation (coverage round 4)
   "not", "do", "does", "did"]

/-- Auxiliaries for negation: "X does not v Y". -/
def auxWords : List String := ["do", "does", "did"]

/-- Modal verbs: "X m v Y" / "X m v". "cannot" is read as not-can. -/
def modalWords : List String :=
  ["can", "cannot", "may", "should", "will", "would", "could", "might"]

/-- Subordinators: "C1 sub C2", always after the main clause (no commas, so a
    fronted subordinate clause could not be split deterministically). -/
def subWords : List String :=
  ["when", "whenever", "although", "though", "while", "after", "before", "since", "once", "until",
   "where", "whereas", "whether"]

/-- Discourse connectives that may open a sentence ("for example" is the
    two-word lead "for" + "example"). -/
def leadWords : List String := ["first", "then", "so", "example"]

/-- Corpus-category verbs. Empty in the main library: the coverage harness fills
    them only in its generated copy (coverage/gen/LangLibCorpus). -/
def corpusVerbs : List String := []

/-- Corpus-category noun words (see corpusVerbs). -/
def corpusNouns : List String := []

/-- The declared verbs (relations). Irreducible for elaboration (the list is long);
    facts about it are proved with `decide +kernel`. -/
@[irreducible] def verbs : List String := corpusVerbs ++
  [ "is", "are", "was", "were", "has", "have", "reads", "read", "guesses",
    "becomes", "looks", "proposes", "rejects", "gets", "decides", "approves",
    "approve", "starts", "follows", "lists", "contains", "makes", "proves",
    "prove", "gives", "states", "state", "tested", "tests", "used", "uses",
    "treated", "grants", "lacks", "names", "guide", "needs", "need", "passed",
    "covers", "fails", "parse", "fail", "checks", "means", "shows", "show",
    "catches", "keeps", "drafts", "writes", "wrote", "matters", "follow",
    "renders", "qualifies", "quotes",
    -- added for a conversation trial in Lean-ready English
    "marks", "links", "changes", "adds", "introduces", "remains", "points",
    "found", "resolves", "shared" ,
    "stops", "reports",
    -- added for a set of agent-assurance rules
    "sends", "switch", "pass", "goes", "verifies", "chases", "pauses", "give",
    "rewinds", "exists", "elapses", "exceeds" ]

/-- The controlled vocabulary for noun phrases (core, hand-curated). -/
def coreNouns : List String :=
  [ "a", "an", "the", "this", "that", "each", "one", "two", "three", "four",
    "five", "ten", "fourteen", "its", "of", "in", "as", "to", "on", "by", "with",
    "for", "from", "between", "yet", "you", "it", "same", "different",
    "new", "real", "small", "simple", "complex", "short", "precise", "wrong",
    "trustworthy", "earlier", "second", "third", "next", "missing",
    "rejected", "accepted", "declared", "controlled", "legal", "sufficient",
    "necessary", "both", "deterministic", "written", "rendered", "restated",
    "Lean", "Lean-ready", "English", "LangLib", "Mathlib", "language", "model",
    "rule", "rules", "meaning", "mistake", "guess", "article", "fix", "form",
    "sentence", "sentences", "proposition", "library", "pattern", "patterns",
    "rendering", "parser", "word", "words", "person", "reader", "subject",
    "verb", "object", "lexicon", "noun", "phrase", "property", "round-trip",
    "theorem", "theorems", "condition", "conditions", "difference", "essay",
    "translator", "visa", "wording", "wordings", "power",
    "authority", "unless", "definition", "requirement", "requirements",
    "criteria", "criterion", "failure", "work", "choice", "intent", "author",
    "idea", "test", "build", "check", "kernel", "proof", "contract", "firm",
    "promise", "promises", "client", "clients", "drafter", "review", "value",
    "parsing", "readers", "page", "beside", "kind", "logic", "scope",
    "grammar", "slice", "vocabulary", "list", "approval", "precision",
    "version", "like", "mathematics", "back", "practical", "unknown",
    "applicant", "present", "days", "183", "presence", "enough", "required",
    "result", "assistant", "step", "thing", "general", "statement",
    "quantifier", "main",
    -- added for the conversation trial: discourse vocabulary
    "narrative", "thread", "connective", "connectives", "reason", "claim",
    "claims", "support", "contrast", "instance", "order", "sequence", "steps",
    "named", "referent", "across", "these", "correction", "measured",
    "threshold", "quantity", "still", "phrases", "discourse", "graph",
    "cycle", "link", "referents", "companion", "eighty-one", "reviewers",
    "final", "draft", "branch", "publication", "weak", "semanticist",
    "previous" ,
    "coverage", "corpus", "essays", "blog", "share", "gain", "largest", "Pareto", "point", "curve", "morning", "late", "hour", "sleep", "measured" ]

/-- Noun-phrase words used in conversation-trial messages (category:
    conversation). Not part of the article's core vocabulary. -/
def conversationNouns : List String :=
  [ "1000", "193", "30.1", "58.0", "10", "9", "GB", "set", "construction", "baseline",
    "percent", "round", "now", "loop", "at", "more", "than", "memory", "code", "pending",
    "patch", "full", "chart", "remaining", "gap", "subordinate", "clause", "conjunction",
    "inside", "quotations", "further", "section", "change", "possible", "7.4", "4.9", "4.2",
    "1.7", "1.2", "3.1", "8", "relative", "clauses", "negation", "modal", "verbs" ]

/-- Noun-phrase words of a set of agent-assurance rules (category: assurance). -/
def assuranceNouns : List String :=
  [ "agent", "admin", "message", "type", "evaluations", "address", "reply", "pay",
    "question", "identity", "document", "chaser", "interval", "case", "limit",
    "operator", "automatic", "unbound", "newer", "daily", "twice" ]

/-- All noun-phrase words: the core vocabulary plus the corpus and conversation
    categories. -/
@[irreducible] def nounWords : List String := corpusNouns ++ conversationNouns ++ assuranceNouns ++ coreNouns

/-- Declared definite referents: noun phrases starting with "the" that are
    resolved globally rather than to an earlier "a" or "an" noun phrase. -/
def globals : List (List String) :=
  [ ["the", "parser"], ["the", "English"], ["the", "meaning"], ["the", "lexicon"],
    ["the", "grammar"], ["the", "idea"], ["the", "subject"], ["the", "verb"],
    ["the", "main", "essay"], ["the", "word", "unless"], ["the", "difference"],
    ["the", "same", "meaning"], ["the", "round-trip", "theorem"],
    ["the", "meaning", "of", "a", "sentence"], ["the", "meaning", "of", "the", "rule"],
    ["the", "meaning", "of", "each", "sentence"], ["the", "intent", "of", "the", "author"],
    ["the", "choice", "of", "words"], ["the", "five", "wordings"],
    ["the", "library", "of", "mathematics", "for", "Lean"], ["the", "discourse", "graph"] ]

end Formalisers.LangLib.Lexicon
