import Lake
open Lake DSL

-- LangLib: constructions of Lean-ready English with a declared meaning each.
-- Stdlib-only, Mathlib-free. Reuses LeanLex's DefKind (definition grades) from
-- the public lean-lex package so a rule's grade and a word's grade are one type.
-- Modules live under `Formalisers.LangLib` and the package is `formalisers-langlib`,
-- so a project can require this library next to another Lean package called
-- `langlib` (root module `Langlib`) without a clash.
package «formalisers-langlib» where

require «formalisers-lean-lex» from git "https://github.com/Formalisers/lean-lex.git" @ "699dd5374878bc580e1d68564114e9511838c632"

@[default_target]
lean_lib «FormalisersLangLib» where
  roots := #[`Formalisers.LangLib, `Formalisers.LangLib.Core, `Formalisers.LangLib.WindTunnel,
    `Formalisers.LangLib.Lexicon, `Formalisers.LangLib.Prose, `Formalisers.LangLib.Discourse,
    `Formalisers.LangLib.Article, `Formalisers.LangLib.Legal, `Formalisers.LangLib.Blog,
    `Formalisers.LangLib.Folio]
