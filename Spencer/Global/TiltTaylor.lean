module

public import Spencer.Global.TiltCoordinate
public import Spencer.Global.BentEndpointPoly
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! A cubic lower bound at negative arguments and a product-form
Taylor certificate for two weighted exponentials. -/
noncomputable section
open Set
namespace Spencer.Global.Tilt
open Spencer.Global.Bent (series series_lower)

theorem cubic_lower {s : ℝ} (hs : 0 ≤ s) :
    1-s+s^2/2-s^3/6 ≤ Real.exp (-s) := by
  let f (x : ℝ) := (1-x+x^2/2-x^3/6) * Real.exp x
  let f' (x : ℝ) := -(x^3/6) * Real.exp x
  have hf (x : ℝ) : HasDerivAt f (f' x) x := by
    have hi := hasDerivAt_id' x
    have he := (((hi.const_sub 1).add ((hi.pow 2).div_const 2)).sub
      ((hi.pow 3).div_const 6)).mul (Real.hasDerivAt_exp x)
    convert he using 1
    all_goals first | rfl | (simp [f',Pi.pow_apply,Pi.sub_apply,Pi.add_apply]; ring)
  have anti : AntitoneOn f (Icc 0 s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc 0 s)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) ?_
    intro x hx
    have hx0 : 0 ≤ x := (show x ∈ Icc 0 s from interior_subset hx).1
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have h := anti (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  simpa [f] using h

theorem series_nonneg (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ series x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [series]
    positivity

def good (z k V S U Y : ℝ) (m n : ℕ) : Prop :=
  let J := S-z*S^2*(1/2)+z^2*S^3*(1/6)
  let a := U * series (z*U) m
  let b := 1 + Y * series Y n
  0 < (a+k-J*(1+z*a))*b - V*(1+z*a)

set_option maxHeartbeats 1000000 in
theorem pair_of_good {z k V S U Y : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hw : 0 ≤ 1-z*k) (hv : 0 ≤ V)
    (hs : 0 ≤ S) (hu : 0 ≤ U) (hy : 0 ≤ Y)
    (hc : good z k V S U Y m n) :
    (1-z*k) * Real.exp (-(z*U)) + z*V * Real.exp (-Y) ≤ Real.exp (-(z*S)) := by
  let a := U * series (z*U) m
  let b := 1 + Y * series Y n
  let J := S-z*S^2*(1/2)+z^2*S^3*(1/6)
  have ha : 0 ≤ a := mul_nonneg hu (series_nonneg m _ (mul_nonneg hz hu))
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hy (series_nonneg n _ hy))
  have hza : 0 < 1+z*a := by positivity
  have hi : 1+z*a ≤ Real.exp (z*U) := by
    unfold a
    rw [← mul_assoc]
    exact series_lower _ _ (mul_nonneg hz hu)
  have hj : b ≤ Real.exp Y := series_lower _ _ hy
  rw [Real.exp_neg (z*U), Real.exp_neg Y,← one_div,← one_div (Real.exp Y)]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hza hi) hw)
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hb hj) (mul_nonneg hz hv))) ?_
  refine le_trans ?_ (cubic_lower (mul_nonneg hz hs))
  have hp : 0 < (a+k-J*(1+z*a))*b - V*(1+z*a) := hc
  have hp' := mul_nonneg hz hp.le
  unfold J at hp'
  field_simp
  linear_combination 12 * hp'

end Spencer.Global.Tilt
