module

public import Spencer.Global.BentData
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A rational lower approximation to the log ratio. Both terms of the
coordinate entropy use this same inequality. The exact remainder has tenth
order at the diagonal. -/
noncomputable section
open Set
namespace Spencer.Global.Bent

def N (a b : ℝ) :=
  137*a^4 + 1762*a^3*b + 3762*a^2*b^2 + 1762*a*b^3 + 137*b^4

def E (a b : ℝ) :=
  30*(a+b)*(a^4 + 24*a^3*b + 76*a^2*b^2 + 24*a*b^3 + b^4)

theorem E_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < E a b := by
  unfold E
  positivity

private theorem dN (x : ℝ) :
    HasDerivAt (fun y => N y 1) (548*x^3 + 5286*x^2 + 7524*x + 1762) x := by
  have hi := hasDerivAt_id' x
  have h := (((((hi.pow 4).const_mul 137).add ((hi.pow 3).const_mul 1762)).add
    ((hi.pow 2).const_mul 3762)).add (hi.const_mul 1762)).add_const 137
  simp only [N,one_pow,mul_one]
  convert h using 1
  all_goals first | rfl | (norm_num [Pi.add_apply,Pi.pow_apply]; ring)

private theorem dE (x : ℝ) :
    HasDerivAt (fun y => E y 1) (30*(5*x^4 + 100*x^3 + 300*x^2 + 200*x + 25)) x := by
  have hi := hasDerivAt_id' x
  have h := ((hi.add_const 1).const_mul 30).mul
    (((((hi.pow 4).add ((hi.pow 3).const_mul 24)).add
    ((hi.pow 2).const_mul 76)).add (hi.const_mul 24)).add_const 1)
  simp only [E,one_pow,mul_one]
  convert h using 1
  all_goals first | rfl | (norm_num [Pi.add_apply,Pi.pow_apply]; ring)

set_option maxHeartbeats 1200000 in
private theorem log_one {a : ℝ} (ha : 1 ≤ a) :
    (a-1)*N a 1 / E a 1 ≤ Real.log a := by
  let F (x : ℝ) := Real.log x - (x-1)*N x 1 / E x 1
  let F' (x : ℝ) := 900*(x-1)^10 / (x*(E x 1)^2)
  have h (x : ℝ) (hx : x ∈ Icc 1 a) : HasDerivAt F (F' x) x := by
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have he := E_pos hx0 zero_lt_one
    have hd := (Real.hasDerivAt_log hx0.ne').sub
      ((((hasDerivAt_id' x).sub_const 1).mul (dN x)).div (dE x) he.ne')
    convert hd using 1
    all_goals try rfl
    dsimp [F']
    field_simp
    unfold N E
    ring
  have mono : MonotoneOn F (Icc 1 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := F') (convex_Icc 1 a)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (show x ∈ Icc 1 a from interior_subset hx).1
    unfold F'
    positivity
  have hh := mono (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  simpa [F,sub_nonneg] using hh

theorem log_ratio {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    (a-b)*N a b / E a b ≤ Real.log (a/b) := by
  have h1 : 1 ≤ a/b := (one_le_div hb).mpr h
  have h2 := E_pos (hb.trans_le h) hb
  have h3 := E_pos (zero_lt_one.trans_le h1) zero_lt_one
  apply le_trans _ (log_one h1)
  apply le_of_eq
  field_simp
  unfold E N
  field_simp

end Spencer.Global.Bent
