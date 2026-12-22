"""Strip proofs from the generated parser copy (used by blog/gen.py).

The copy (Formalisers/LangLib/Blog/Parser/Prose.lean) differs from Formalisers/LangLib/Prose.lean only in its verb
list. Its round-trip and segmentation theorems are proved on Formalisers/LangLib/Prose.lean, for every verb
list satisfying the disjointness facts, which the copy re-checks by decide (`verbs_disjoint_grammar`
is kept). Re-elaborating the general proofs for the copy cost more than 5 minutes and 2 GB on the
the build machine (28/11/2026), so the copy keeps definitions, instances, and the theorems that definitions
use, and drops the rest.
"""
import re

TOP = re.compile(r"^(theorem|private theorem|def|private def|@\[|structure|inductive|instance|abbrev|namespace|end |open |/-!|/--|set_option|section|deriving)")


def strip(text, keep=("verbs_disjoint_grammar",)):
    lines = text.split("\n")
    blocks, cur = [], []
    for ln in lines:
        if TOP.match(ln) and cur:
            blocks.append(cur); cur = []
        cur.append(ln)
    blocks.append(cur)
    # attach a doc comment block to the declaration that follows it
    merged, pend = [], []
    for b in blocks:
        if b[0].startswith("/--"):
            pend += b; continue
        merged.append(pend + b); pend = []
    if pend:
        merged.append(pend)
    def name(b):
        for ln in b:
            m = re.match(r"^(?:private )?theorem\s+(\S+)", ln)
            if m:
                return m.group(1)
        return None
    code = lambda b: re.sub(r"/-.*?-/|--[^\n]*", "", "\n".join(b), flags=re.S)
    other = "\n".join(code(b) for b in merged if name(b) is None)
    out = []
    for b in merged:
        n = name(b)
        if n is None or n in keep or re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", other):
            out.append("\n".join(b))
    return "\n".join(out)
