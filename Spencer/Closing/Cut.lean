module

public import Spencer.Global.Jet

@[expose] public section

/-! # Smooth termination of the auxiliary profile -/

open Set Filter Topology
noncomputable section
namespace Spencer.Closing

def cutoff (l : ℝ) (f : ℝ → ℝ) (x : ℝ) := if x ≤ l then f x else 0

lemma cutoff_deriv {l : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ x, HasDerivAt f (f' x) x) (h₀ : f l = 0) (h₁ : f' l = 0) (x : ℝ) :
    HasDerivAt (cutoff l f) (cutoff l f' x) x := by
  rcases lt_trichotomy x l with hl | he | hr
  · rw [cutoff, if_pos hl.le]
    apply (h x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with y hy
    exact if_pos (le_of_lt hy)
  · subst x
    rw [cutoff,if_pos le_rfl,h₁,hasDerivAt_iff_tendsto_slope_left_right]
    have h' := h l
    rw [h₁] at h'
    constructor
    · apply (hasDerivAt_iff_tendsto_slope_left_right.mp h').1.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [slope,cutoff,if_pos (le_of_lt (show y < l from hy)),if_pos le_rfl]
    · apply (hasDerivAt_iff_tendsto_slope_left_right.mp (hasDerivAt_const l (0:ℝ))).2.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [slope,cutoff,if_neg (not_le.mpr (show l < y from hy)),if_pos le_rfl,h₀]
  · rw [cutoff, if_neg (not_le.mpr hr)]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy
    exact if_neg (not_le.mpr hy)

end Spencer.Closing
