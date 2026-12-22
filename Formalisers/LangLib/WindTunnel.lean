/-
  Formalisers.LangLib.WindTunnel — the three '183 days' variants from
  "The Legal Reasoning Wind Tunnel" (essay "legal-reasoning-wind-tunnel" (link withheld)),
  which the essay grouped as intended paraphrases of one rule.

  In LangLib each variant gets its own construction, and the kernel shows the
  three are different rules:

    V1  "An applicant qualifies if ... at least 183 days."        sufficient
    V2  "The visa may be granted to an applicant who ..."         permission
    V3  "An applicant does not qualify unless ... 183 days."      necessary
        (as written, V3 is Rejected: 'not' and 'unless' are undefined words;
         its Lean-ready restatement is the necessary-condition form)
-/
import Formalisers.LangLib.Core

namespace Formalisers.LangLib.WindTunnel
open Formalisers.LangLib

def present  : Ident := ⟨"present_183_days", by decide⟩
def qualifies : Ident := ⟨"applicant_qualifies", by decide⟩
def minister : Ident := ⟨"minister", by decide⟩
def visa     : Ident := ⟨"visa", by decide⟩

def v1 : List String := ["applicant_qualifies", "holds", "if", "present_183_days", "holds"]
def v2 : List String := ["minister", "may", "grant", "visa", "if", "present_183_days", "holds"]
def v3asWritten : List String :=
  ["applicant_qualifies", "does", "not", "hold", "unless", "present_183_days", "holds"]
def v3 : List String := ["applicant_qualifies", "holds", "only", "if", "present_183_days", "holds"]

theorem v1_kind : (parse v1).kind = "sufficient" := by decide
theorem v2_kind : (parse v2).kind = "permission" := by decide
theorem v3_as_written_rejected : (parse v3asWritten).kind = "rejected" := by decide
theorem v3_kind : (parse v3).kind = "necessary" := by decide

/-- V1 and V3 are different rules: a world where V3 holds and V1 fails. -/
theorem v1_ne_v3 : ∃ env : Env,
    lower env (.necessaryCondition present qualifies)
      ∧ ¬ lower env (.sufficientCondition present qualifies) :=
  suff_ne_nec present qualifies (by decide)

/-- V1 and V2 are different rules: the applicant qualifies, yet nobody is
    permitted to grant the visa, so V1 holds and V2 fails. -/
theorem v1_ne_v2 : ∃ env : Env,
    lower env (.sufficientCondition present qualifies)
      ∧ ¬ lower env (.permission minister visa present) := by
  refine ⟨⟨fun _ => True, fun _ _ => False⟩, fun _ => trivial, ?_⟩
  intro h; exact h trivial

/-- They coincide only when both directions are stated: the if-and-only-if
    form is exactly V1 together with V3. -/
theorem v1_and_v3_is_iff (env : Env) :
    (lower env (.necessaryCondition present qualifies)
      ∧ lower env (.sufficientCondition present qualifies))
      ↔ lower env (.necessaryAndSufficient present qualifies) :=
  nec_and_suff_iff env present qualifies

#eval (parse v3asWritten) matches .rejected _
#eval match parse v3asWritten with | .rejected d => d | _ => ""

end Formalisers.LangLib.WindTunnel
