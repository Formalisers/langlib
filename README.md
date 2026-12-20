# LangLib

**Lean-ready English: sentence constructions, each with one declared meaning in Lean.**

LangLib is to English constructions what a mathematics library is to
mathematics: a library of sentence patterns, each with a grammar pattern, a
typed meaning (the semantic IR), a canonical rendering, a lowering to a Lean
proposition, and theorems about them. Anything outside the controlled subset
is rejected with a reason rather than guessed.

## Glossary

| Term | Meaning |
|---|---|
| Lean-ready English | A controlled subset of English in which every accepted sentence maps to exactly one IR value. |
| Semantic IR | The typed tree (`LangLib.IR`) recording what a sentence means. English and Lean are views of it. |
| Canonical English | The single rendering `render` produces for an IR value. |
| Round-trip fidelity | `parse (render a) = .ok a` for every `a` (theorem `parse_render`). |

## Contents

| Module | What |
|---|---|
| `LangLib/Core.lean` | First slice: sufficient / necessary / iff conditions, permission, `never`; round-trip theorem; reuses `LeanLex.DefKind`. |
| `LangLib/WindTunnel.lean` | Worked example: three wordings of a residence-days rule shown to mean different things. |
| `LangLib/Lexicon.lean`, `LangLib/Prose.lean` | The prose grammar (clauses, quantifiers, obligation, connectives) with a general round-trip proof. |
| `LangLib/Discourse.lean` | The narrative layer: leads, joiners, named referents, and an acyclic support graph. |
| `LangLib/Article.lean` | A companion article written entirely in Lean-ready English, checked by `decide +kernel`. |
| `LangLib/Blog/` | Claims of a series of published essays restated in Lean-ready English, with summary rules proved sound (`Blog.Algebra.apply_sound`, `chainOk_sound`). Values live in `blog/`; `blog/gen.py` regenerates the modules (see `blog/README.md`). |
| `LangLib/Folio.lean` | Links from defined terms to FOLIO (Federated Open Legal Information Ontology) identifiers, as SKOS `relatedMatch` / `exactMatch`, with an exact match guarded by a recorded check. |

Axioms used: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`.

## Build

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`).

LangLib depends on [LeanLex](https://github.com/Formalisers/lean-lex), the lexicon. The lakefile requires it by git URL, pinned to one commit, so `lake build` fetches it:

```sh
git clone https://github.com/Formalisers/langlib.git
cd langlib && lake build
```

A full build is kernel-heavy (the article and blog checks dominate); expect
several minutes and a few GB of memory. `blog/build_seq.sh` builds the blog
modules one at a time under a memory cap.

## Licence

Apache License 2.0: see `LICENSE` and `NOTICE`.

