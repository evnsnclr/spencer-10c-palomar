module

public import Spencer.Empirical.MixedCut
public import Spencer.Closing.Mass

@[expose] public section

/-! # Accounting for the homogeneous moment by partial reconstruction -/
open Finset Module
noncomputable section
namespace Spencer.Closing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

theorem partialSquare {P W Y M α : ℝ} (hM : 0 < M)
    (hp : (1-α) * P^2 ≤ α*W*Y) :
    (max 0 (1-α) * (Real.sqrt M)⁻¹ * P)^2 ≤ max 0 (1-α) * α * Y / M * W := by
  rcases le_total (1-α) 0 with h|h
  · simp [max_eq_left h]
  rw [max_eq_right h, mul_pow,mul_pow,inv_pow,Real.sq_sqrt hM.le]
  calc
    _ = ((1-α) * ((1-α)*P^2)) / M := by ring
    _ ≤ ((1-α) * (α*W*Y)) / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp h) hM.le
    _ = _ := by ring

theorem partialBudget {M α : ℝ} (Y : ι → ℝ)
    (hM : 0 < M) (hα : 0 ≤ α) (hz : ∑ i, Y i ≤ M) :
    (∑ i, max 0 (1-α) * α * Y i / M) + (1 - max 0 (1-α))^2 ≤ α := by
  rw [← sum_div,← mul_sum]
  rcases le_total (1-α) 0 with h|h
  · rw [max_eq_left h]
    simp only [zero_mul,zero_div,zero_add,sub_zero,one_pow]
    linarith
  rw [max_eq_right h]
  have le : (1-α) * α * ∑ i, Y i ≤ (1-α) * α * M :=
    mul_le_mul_of_nonneg_left hz (mul_nonneg h hα)
  linarith only [(div_le_iff₀ hM).mpr le]

theorem partialRank [DecidableEq ι]
    (g : E) (b : ι → E) (W Y P : ι → ℝ)
    (S : Finset ι) {ξ N M α : ℝ} (hξ : 0 < ξ) (hM : 0 < M) (hα : 0 ≤ α)
    (hb : ∀ i, ‖b i‖^2 ≤ N) (hW : ∀ i, i ∉ S → 0 < W i)
    (hY : ∀ i, 0 ≤ Y i) (hz : ∑ i, Y i ≤ M)
    (hp : ∀ i, i ∉ S → (1-α) * (P i)^2 ≤ α * W i * Y i)
    (hl : ∀ w : E, inner ℝ g w = 0 → (∀ i ∈ S, inner ℝ (b i) w = 0) →
      ξ * ‖w‖^2 ≤ (∑ i, W i * (inner ℝ (b i) w)^2) +
        (∑ i, P i * inner ℝ (b i) w)^2 / M) :
    ((finrank ℝ E : ℝ) - 1 - α - S.card) * ξ ≤
      (∑ i, if i ∈ S then 0 else W i) * N := by
  let x := max 0 (1-α)
  let a : Unit → E := fun _ => (Real.sqrt M)⁻¹ • ∑ i, P i • b i
  have ha (w : E) :
      inner ℝ (a ()) w = (Real.sqrt M)⁻¹ * (∑ i, P i * inner ℝ (b i) w) := by
    simp only [a, real_inner_smul_left, sum_inner]
  refine Empirical.mixedCut g b W a (fun _ i => x * (Real.sqrt M)⁻¹ * P i)
    (fun _ _ => 1-x) (fun i => x * α * Y i / M) S hξ hb hW ?_ ?_ ?_ ?_ ?_
  · intro i
    exact div_nonneg (mul_nonneg (mul_nonneg (le_max_left _ _) hα) (hY i)) hM.le
  · intro i hi
    simpa only [Fintype.sum_unique] using partialSquare hM (hp i hi)
  · simpa only [Fintype.sum_unique] using partialBudget Y hM hα hz
  · intro w hw h
    simp only [Fintype.sum_unique,ha,mul_pow,
      inv_pow,Real.sq_sqrt hM.le]
    simpa only [div_eq_mul_inv,mul_comm] using hl w hw h
  · rintro w _ _ ⟨⟩
    simp only [Fintype.sum_unique,ha,
      mul_assoc,← mul_sum]
    ring

end Spencer.Closing
