/-
  Formalisers.LangLib.Legal — Lean-ready English for statutory timing, thresholds and exceptions.

  Four constructions, each with ONE declared meaning, added by the lawlib work (UK, EU,
  Australian and US provisions):

    Deadline      "L happens within N U after E happens."   E at or before L, and L at most N U after E
    AtLeast       "X is at least N U."                      N U <= value of X
    AtMost        "X is at most N U."                       value of X <= N U
    UnlessHolds   "X holds unless C holds."                 if C does not hold then X holds

  N is a number word from a closed table (so every sentence round-trips); U is hours, days or
  weeks (fixed lengths). Months and years are rejected with a diagnostic: they have no fixed
  length and need a calendar (see lawlib's `LawLib.Calendar`). `unless` is given the weakest
  reading that legal drafting supports: a sufficient condition, never a necessary one. Anything
  outside the fragment is Rejected; nothing is guessed. Names are `Formalisers.LangLib.Ident`s, so the Core
  grammar words stay reserved.
-/
import Formalisers.LangLib.Core

namespace Formalisers.LangLib.Legal

open Formalisers.LangLib

/-! ## § 1  Number words and units. -/

def numTable : List (String × Nat) :=
  [("one", 1), ("two", 2), ("three", 3), ("four", 4), ("five", 5), ("six", 6), ("seven", 7),
   ("ten", 10), ("twelve", 12), ("fourteen", 14), ("twenty-eight", 28), ("thirty", 30),
   ("forty-five", 45), ("forty-eight", 48), ("sixty", 60), ("seventy-two", 72), ("ninety", 90)]

/-- A number word from `numTable`; the proof makes every value renderable and re-parseable. -/
structure Count where
  word : String
  ok   : (numTable.lookup word).isSome = true

def Count.val (c : Count) : Nat := (numTable.lookup c.word).getD 0

def mkCount (w : String) : Option Count :=
  if h : (numTable.lookup w).isSome = true then some ⟨w, h⟩ else none

theorem mkCount_word (c : Count) : mkCount c.word = some c := by
  unfold mkCount; rw [dif_pos c.ok]

/-- Units of fixed length. Months and years are deliberately absent. -/
inductive TimeUnit where
  | hours | days | weeks
  deriving Repr, DecidableEq

def TimeUnit.word : TimeUnit → String
  | .hours => "hours" | .days => "days" | .weeks => "weeks"

def TimeUnit.ofWord : String → Option TimeUnit
  | "hours" => some .hours | "days" => some .days | "weeks" => some .weeks | _ => none

def TimeUnit.inHours : TimeUnit → Nat
  | .hours => 1 | .days => 24 | .weeks => 168

theorem TimeUnit.ofWord_word (u : TimeUnit) : TimeUnit.ofWord u.word = some u := by cases u <;> rfl

/-! ## § 2  IR, rendering, parsing. -/

inductive IR where
  | deadline    (later earlier : Ident) (n : Count) (u : TimeUnit)
  | atLeast     (x : Ident) (n : Count) (u : TimeUnit)
  | atMost      (x : Ident) (n : Count) (u : TimeUnit)
  | unlessHolds (x c : Ident)

def render : IR → List String
  | .deadline l e n u => [l.name, "happens", "within", n.word, u.word, "after", e.name, "happens"]
  | .atLeast x n u => [x.name, "is", "at", "least", n.word, u.word]
  | .atMost x n u => [x.name, "is", "at", "most", n.word, u.word]
  | .unlessHolds x c => [x.name, "holds", "unless", c.name, "holds"]

inductive Parsed where
  | ok (a : IR)
  | rejected (diagnostic : String)

def Parsed.kind : Parsed → String
  | .ok (.deadline ..) => "deadline"
  | .ok (.atLeast ..) => "atLeast"
  | .ok (.atMost ..) => "atMost"
  | .ok (.unlessHolds ..) => "unless"
  | .rejected _ => "rejected"

def unitDiag (u : String) : String :=
  if u == "months" || u == "years" then
    s!"'{u}' has no fixed length; use hours, days or weeks, or model the calendar"
  else s!"'{u}' is not a unit of this fragment (hours, days, weeks)"

def parse : List String → Parsed
  | [l, "happens", "within", n, u, "after", e, "happens"] =>
      match mkIdent l, mkIdent e, mkCount n, TimeUnit.ofWord u with
      | .ok l', .ok e', some n', some u' => .ok (.deadline l' e' n' u')
      | .error d, _, _, _ => .rejected d
      | _, .error d, _, _ => .rejected d
      | _, _, none, _ => .rejected s!"'{n}' is not a number word of this fragment"
      | _, _, _, none => .rejected (unitDiag u)
  | [x, "is", "at", "least", n, u] =>
      match mkIdent x, mkCount n, TimeUnit.ofWord u with
      | .ok x', some n', some u' => .ok (.atLeast x' n' u')
      | .error d, _, _ => .rejected d
      | _, none, _ => .rejected s!"'{n}' is not a number word of this fragment"
      | _, _, none => .rejected (unitDiag u)
  | [x, "is", "at", "most", n, u] =>
      match mkIdent x, mkCount n, TimeUnit.ofWord u with
      | .ok x', some n', some u' => .ok (.atMost x' n' u')
      | .error d, _, _ => .rejected d
      | _, none, _ => .rejected s!"'{n}' is not a number word of this fragment"
      | _, _, none => .rejected (unitDiag u)
  | [x, "holds", "unless", c, "holds"] =>
      match mkIdent x, mkIdent c with
      | .ok x', .ok c' => .ok (.unlessHolds x' c')
      | .error d, _ => .rejected d
      | _, .error d => .rejected d
  | _ => .rejected "unsupported construction: the sentence matches none of the declared legal patterns"

def parseString (s : String) : Parsed := parse (tokenize s)

/-- **Round-trip fidelity** for every IR value of the legal fragment. -/
theorem parse_render (a : IR) : parse (render a) = .ok a := by
  cases a <;> simp [render, parse, mkIdent_of_ok, mkCount_word, TimeUnit.ofWord_word]

/-! ## § 3  Lowering. -/

/-- What the names mean: the hour at which each event happened, a quantity in hours for each
named measure, and which conditions hold. -/
structure Env where
  when_ : String → Option Nat
  qty   : String → Nat
  holds : String → Prop

def lower (env : Env) : IR → Prop
  | .deadline l e n u =>
      ∀ tl te, env.when_ l.name = some tl → env.when_ e.name = some te →
        te ≤ tl ∧ tl ≤ te + n.val * u.inHours
  | .atLeast x n u => n.val * u.inHours ≤ env.qty x.name
  | .atMost x n u => env.qty x.name ≤ n.val * u.inHours
  | .unlessHolds x c => ¬ env.holds c.name → env.holds x.name

/-! ## § 4  Theorems. -/

/-- "At least" and "at most" together pin the quantity when the bounds meet. -/
theorem atLeast_atMost_eq (env : Env) (x : Ident) (n : Count) (u : TimeUnit)
    (h1 : lower env (.atLeast x n u)) (h2 : lower env (.atMost x n u)) :
    env.qty x.name = n.val * u.inHours :=
  Nat.le_antisymm h2 h1

/-- A longer minimum is a stronger rule. -/
theorem atLeast_weaken (env : Env) (x : Ident) (n m : Count) (u : TimeUnit)
    (hnm : m.val ≤ n.val) (h : lower env (.atLeast x n u)) : lower env (.atLeast x m u) :=
  Nat.le_trans (Nat.mul_le_mul_right _ hnm) h

/-- A longer deadline is a weaker rule. -/
theorem deadline_weaken (env : Env) (l e : Ident) (n m : Count) (u : TimeUnit)
    (hnm : n.val ≤ m.val) (h : lower env (.deadline l e n u)) : lower env (.deadline l e m u) :=
  fun tl te hl he =>
    let ⟨h1, h2⟩ := h tl te hl he
    ⟨h1, Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hnm) _)⟩

/-- `unless` is a sufficient condition: if the exception condition fails, the rule's subject holds;
and nothing is said when the exception condition holds. -/
theorem unless_of_not (env : Env) (x c : Ident) (h : lower env (.unlessHolds x c))
    (hc : ¬ env.holds c.name) : env.holds x.name := h hc

/-- It is not a necessary condition: a world where both `x` fails and `c` holds satisfies it, so
the rule never forbids `x` merely because `c` holds. -/
theorem unless_not_necessary (x c : Ident) (hxc : x.name ≠ c.name) :
    ∃ env : Env, lower env (.unlessHolds x c) ∧ env.holds c.name ∧ ¬ env.holds x.name := by
  refine ⟨⟨fun _ => none, fun _ => 0, fun s => s = c.name⟩, ?_, rfl, ?_⟩
  · intro hn; exact absurd rfl hn
  · intro h; exact hxc h

/-! ## § 5  Checked examples. -/

#guard (parseString "notification happens within seventy-two hours after awareness happens.").kind == "deadline"
#guard (parseString "notice is at least four weeks.").kind == "atLeast"
#guard (parseString "fine is at most ninety days.").kind == "atMost"
#guard (parseString "transfer holds unless exemption holds.").kind == "unless"
#guard (parseString "notification happens within three months after awareness happens.").kind == "rejected"
#guard (parseString "notification happens within thirteen days after awareness happens.").kind == "rejected"
#guard (parseString "notice is at least four fortnights.").kind == "rejected"

end Formalisers.LangLib.Legal
