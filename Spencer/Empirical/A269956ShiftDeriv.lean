module

public import Spencer.Empirical.A269956ShiftData
public import Spencer.Global.BivarJets

@[expose] public section

/-! # Smoothness of the polynomial resource shift -/
namespace Spencer.Empirical.A269956
open Spencer.Global.Bivar

theorem shift_smooth (v : ℝ) : HasDerivAt σ (σp v) v := by
  have hs := (movingSmooth_eval σnum [] lo Δ D 1).L_deriv v
  simp only [div_div] at hs
  exact hs

theorem shift_diff : Differentiable ℝ σp := by
  have hs := (movingSmooth_eval σnum [] lo Δ D 1).Lp_diff
  simp only [div_div] at hs
  exact hs

end Spencer.Empirical.A269956
