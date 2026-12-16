module

public import Spencer.Global.TiltEndpointPoly
public import Spencer.Global.TiltPanels

@[expose] public section

/-! Normalize the shifted exponents into the two Taylor tests. -/
noncomputable section
open Set
namespace Spencer.Global.Tilt
open Spencer.Global.Bent (Poly)
namespace Check295

set_option maxHeartbeats 1000000 in
theorem panel_bound {T t : ℝ} {A B C : Poly}
    (ht : 0 ≤ T) (hv : 0 ≤ t) (hk : 0 ≤ rule295.kappa t - T)
    (ha : ∀ x, A.atR x = T) (hb : ∀ x, B.atR x = rule295.kappa t-T)
    (hc : ∀ x, C.atR x = T*t/rule295.alphaLo/rule295.R)
    (h : valid A B C = true) : rule295.PanelBound T t := by
  intro x hx
  have hh := valid_good h hx
  rw [ha,hb,hc] at hh
  obtain ⟨hl,h₁,h₂,hq,hd,_⟩ := signs hx
  have hz : 0 ≤ z x := sub_nonneg.mpr hx.2
  have hV : 0 ≤ rule295.V x := (hl.trans h₂).le
  have hw : 0 ≤ 1-z x*rule295.k x := by
    change 0 ≤ rule295.wt x true
    apply le_trans hq.le
    rw [← sub_nonneg, Rule.wt_q]
    exact mul_nonneg hz (sub_nonneg.mpr h₁.le)
  have hR : 0 < rule295.R := by norm_num [Rule.R,rule295]
  have hL : 0 < rule295.alphaLo := by norm_num [rule295]
  have hlam : 0 < rule295.lam := by norm_num [Rule.lam,rule295]
  have hx0 := hx.1
  have hs : 0 ≤ T*t/rule295.alphaLo/rule295.R * rule295.diag x := by positivity
  have hp := pair_of_good hz hw hV hs ht (by positivity) hh.1
  have hm := pair_of_good hz hw hV hs (by positivity) (by positivity) hh.2
  rw [Rule.budget_eq]
  constructor
  · unfold Rule.tFactor Rule.tDecay
    simp only [Rule.wt,if_true,Bool.false_eq_true,if_false,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
    convert hp using 2 <;> congr 2 <;> (try unfold z) <;> ring
  · unfold Rule.tFactor Rule.tDecay
    simp only [Rule.wt,if_true,Bool.false_eq_true,if_false,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
    convert hm using 2 <;> congr 2 <;> (try unfold z) <;> ring

end Check295
end Spencer.Global.Tilt
