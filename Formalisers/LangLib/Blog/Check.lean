/-
  Formalisers.LangLib.Blog.Check — the verdict on one sentence of the blog translation.

  A sentence is accepted only if (1) it contains no declared vague word,
  (2) the prose grammar parses it, and (3) every word inside its noun phrases
  is in the controlled vocabulary (Lexicon.nounWords plus the blog category,
  Blog.Lexicon.blogNouns). Otherwise the verdict names the reason. Vague words
  are rejected with their reason rather than given a plausible meaning, as
  `undefinedWords` does in Formalisers.LangLib.Core.
-/
import Formalisers.LangLib.Blog.Algebra
import Formalisers.LangLib.Blog.Lexicon
import Formalisers.LangLib.Blog.Parser.Fresh

namespace Formalisers.LangLib.Blog
open Formalisers.LangLibBlog.Prose Formalisers.LangLibBlog.Lexicon

def nounOk (w : String) : Bool := nounWords.contains w || Lexicon.blogNouns.contains w

def isVague (w : String) : Bool := Lexicon.vagueWords.any (fun p => p.1 == w)

def diagnose (s : String) : String :=
  let ws := toks s
  match ws.find? isVague with
  | some w => "rejected: vague word " ++ w
  | none =>
    match parse ws with
    | none => "rejected: no construction"
    | some st =>
      match ((names st).flatMap (·.words)).find? (fun w => !nounOk w) with
      | some w => "rejected: undefined word " ++ w
      | none => kind st

def accepted (s : String) : Bool := !((diagnose s).startsWith "rejected")

end Formalisers.LangLib.Blog
