#!/bin/bash
# One module at a time, two Lean threads and 300 s per module.
# No virtual-memory cap: from Lean v4.36.0 the toolchain maps .olean.private files and reserves thread
# stacks, so `ulimit -v` fails before any proof is checked; the thread count bounds resident memory instead.
cd "$(dirname "$0")/.."
mods="LangLib.Blog.Parser.Fresh LangLib.Blog.Parser.Lexicon LangLib.Blog.Parser.Prose LangLib.Blog.Algebra LangLib.Blog.Lexicon LangLib.Blog.Check"
for f in LangLib/Blog/Posts/*.lean; do mods="$mods LangLib.Blog.Posts.$(basename $f .lean)"; done
mods="$mods LangLib.Blog.Summary"
for f in LangLib/Blog/Steps/*.lean; do mods="$mods LangLib.Blog.Steps.$(basename $f .lean)"; done
mods="$mods LangLib.Blog.Derivation LangLib.Blog"
for m in $mods; do
  s=$(date +%s)
  ( LEAN_NUM_THREADS=2 timeout 300 nice lake build $m > blog/.eval/seq.log 2>&1 ); e=$?
  t=$(( $(date +%s)-s ))
  echo "$m exit=$e ${t}s"
  if [ $e -ne 0 ]; then tail -20 blog/.eval/seq.log; exit $e; fi
done
echo ALL-OK
