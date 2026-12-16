module

public import Spencer.Global.TiltVertex
public import Spencer.Global.TiltScalar
public import Spencer.Global.R295.RankMarginData

@[expose] public section

/-! # The tilted vertex rule for the radius 0.295 resource -/

open Finset
noncomputable section
namespace Spencer.Global.R295
open Tilt (rule295 scalar295)

def rule295Vertex : VertexRule where
  cutoff := rule295.t₀
  envelope := rule295.Q
  cost u := rule295.Q (Round.alpha * u)
  scaled _ := rfl
  vertex := by
    intro n R hn A ha x hx hv Δ hu hs
    have hr : (∑ j, R.ρ (x j)) = rule295.R := by
      have hn' : 0 < (n : ℝ) := by positivity
      unfold Profile.value at hv
      rw [div_eq_iff hn'.ne', div_mul_cancel₀ _ hn'.ne'] at hv
      change (∑ j, R.ρ (x j)) = 1 + 0.65
      linarith
    have hb : (∑ j, rule295.budget (x j)) ≤ rule295.R := by
      rw [← hr]
      exact sum_le_sum fun j _ => R.lower (x j) (hx j)
    exact rule295.vertex scalar295 A ha x hx hb Δ hu hs

end Spencer.Global.R295
