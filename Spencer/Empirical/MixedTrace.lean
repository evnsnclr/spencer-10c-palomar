module

public import Spencer.Empirical.MatrixTrace

@[expose] public section

/-! # Factoring the rank correction through the diagonal rows and itself -/
open Finset Module Submodule
noncomputable section
namespace Spencer.Empirical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def rowMap (b : ι → E) (a : κ → E) : E →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun w := WithLp.toLp 2 (Sum.elim (fun i => inner ℝ (b i) w) (fun l => inner ℝ (a l) w))
  map_add' x y := by
    apply PiLp.ext
    rintro (i|j) <;> simp [inner_add_right]
  map_smul' s x := by
    apply PiLp.ext
    rintro (i|j) <;> simp [real_inner_smul_right]

theorem rowMap_norm (b : ι → E) (a : κ → E) (w : E) :
    ‖rowMap b a w‖^2 = (∑ i, (inner ℝ (b i) w)^2) + ∑ j, (inner ℝ (a j) w)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  rfl

def coeffRows (R : κ → ι → ℝ) (X : κ → κ → ℝ) (l : κ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (R l) (X l))

theorem coeffRows_norm (R : κ → ι → ℝ) (X : κ → κ → ℝ) (l : κ) :
    ‖coeffRows R X l‖^2 = (∑ i, R l i ^ 2) + ∑ j, X l j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  rfl


theorem rowMap_inner (b : ι → E) (a : κ → E) (R : κ → ι → ℝ) (X : κ → κ → ℝ)
    (l : κ) (w : E) :
    inner ℝ (coeffRows R X l) (rowMap b a w) =
      (∑ i, R l i * inner ℝ (b i) w) + ∑ j, X l j * inner ℝ (a j) w := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  simp [rowMap,coeffRows,mul_comm]

variable [FiniteDimensional ℝ E]

theorem mixedTrace (K : Submodule ℝ E) (b : ι → E) (a : κ → E)
    (R : κ → ι → ℝ) (X : κ → κ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (hl : ∀ w ∈ K, ξ * ‖w‖^2 ≤ (∑ i, (inner ℝ (b i) w)^2) +
      ∑ l, (inner ℝ (a l) w)^2)
    (ha : ∀ w ∈ K, ∀ l, (∑ i, R l i * inner ℝ (b i) w) +
      (∑ j, X l j * inner ℝ (a j) w) = inner ℝ (a l) w) :

    (finrank ℝ K : ℝ) * ξ ≤ (∑ i, ‖b i‖^2) +
      ξ * ((∑ i, ∑ l, R l i ^ 2) + ∑ l, ∑ j, X l j ^ 2) := by
  have h := factoredTrace (T:=rowMap b a) (K:=K) b (coeffRows R X) hξ
    (by intro w hw; rw [rowMap_norm]; exact hl w hw) (by
      intro w hw
      simp only [rowMap_norm,rowMap_inner,ha w hw,le_refl])
  simp only [coeffRows_norm,sum_add_distrib] at h
  rw [sum_comm (f := fun i l => R l i ^ 2)]
  exact h

end Spencer.Empirical

