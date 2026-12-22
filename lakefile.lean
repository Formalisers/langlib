import Lake
open Lake DSL

-- LangLib: constructions of Lean-ready English with a declared meaning each.
-- Stdlib-only, Mathlib-free. Reuses LeanLex's DefKind (definition grades) from
-- the public lean-lex package so a rule's grade and a word's grade are one type.
-- Modules live under the root `FormalisersLangLib`, declarations in the namespace
-- `Formalisers.LangLib`, and the package is `formalisers-langlib`, so a project can
-- require this library next to another Lean package called `langlib` (root module
-- `Langlib`) without a clash. The module root is one component on purpose: Lean
-- resolves a module by the first search-path entry holding a directory named after
-- its root, so two packages must never share a root directory such as `Formalisers/`.
package «formalisers-langlib» where

require «formalisers-lean-lex» from git "https://github.com/Formalisers/lean-lex.git" @ "8f6c119b06e6a5f2a88c604e835ab0840881728d"

@[default_target]
lean_lib «FormalisersLangLib» where
  roots := #[`FormalisersLangLib, `FormalisersLangLib.Core, `FormalisersLangLib.WindTunnel,
    `FormalisersLangLib.Lexicon, `FormalisersLangLib.Prose, `FormalisersLangLib.Discourse,
    `FormalisersLangLib.Article, `FormalisersLangLib.Legal, `FormalisersLangLib.Blog,
    `FormalisersLangLib.Folio]
