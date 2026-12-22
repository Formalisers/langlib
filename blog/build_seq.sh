#!/bin/bash
# One module at a time, two Lean threads and 300 s per module.
# No virtual-memory cap: from Lean v4.36.0 the toolchain maps .olean.private files and reserves thread
# stacks, so `ulimit -v` fails before any proof is checked; the thread count bounds resident memory instead.
cd "$(dirname "$0")/.."
mods="FormalisersLangLib.Blog.Parser.Fresh FormalisersLangLib.Blog.Parser.Lexicon FormalisersLangLib.Blog.Parser.Prose FormalisersLangLib.Blog.Algebra FormalisersLangLib.Blog.Lexicon FormalisersLangLib.Blog.Check"
for f in FormalisersLangLib/Blog/Posts/*.lean; do mods="$mods FormalisersLangLib.Blog.Posts.$(basename $f .lean)"; done
mods="$mods FormalisersLangLib.Blog.Summary"
for f in FormalisersLangLib/Blog/Steps/*.lean; do mods="$mods FormalisersLangLib.Blog.Steps.$(basename $f .lean)"; done
mods="$mods FormalisersLangLib.Blog.Derivation FormalisersLangLib.Blog"
for m in $mods; do
  s=$(date +%s)
  ( LEAN_NUM_THREADS=2 timeout 300 nice lake build $m > blog/.eval/seq.log 2>&1 ); e=$?
  t=$(( $(date +%s)-s ))
  echo "$m exit=$e ${t}s"
  if [ $e -ne 0 ]; then tail -20 blog/.eval/seq.log; exit $e; fi
done
echo ALL-OK
