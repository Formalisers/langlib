import Lake
open Lake DSL

-- LangLib: constructions of Lean-ready English with a declared meaning each.
-- Stdlib-only, Mathlib-free. Reuses LeanLex's DefKind (definition grades) from
-- the public lean-lex package so a rule's grade and a word's grade are one type.
package «langlib» where

require «lean-lex» from git "https://github.com/Formalisers/lean-lex.git" @ "f9fb64909b349b3bc5bc1c32fd8c3add0f42aa9b"

@[default_target]
lean_lib «LangLib» where
  roots := #[`LangLib, `LangLib.Core, `LangLib.WindTunnel, `LangLib.Lexicon, `LangLib.Prose, `LangLib.Discourse, `LangLib.Article, `LangLib.Legal, `LangLib.Blog, `LangLib.Folio]
