module

public import Spencer.Empirical.MixedTrace

@[expose] public section

/-! # Spectral cutoff with an arbitrary matrix rank certificate -/
open Finset Module Submodule
noncomputable section
namespace Spencer.Empirical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The matrix X represents the residual acting on the correction rows.
The reconstruction need only hold along surviving tangents. -/
theorem mixedCut [DecidableEq ι]
    (g : E) (b : ι → E) (W : ι → ℝ) (a : κ → E)
    (R : κ → ι → ℝ) (X : κ → κ → ℝ) (L : ι → ℝ)
    (S : Finset ι) {ξ N τ : ℝ} (hξ : 0 < ξ)
    (hb : ∀ i, ‖b i‖^2 ≤ N) (hW : ∀ i, i ∉ S → 0 < W i)
    (hL : ∀ i, 0 ≤ L i)
    (hr : ∀ i, i ∉ S → ∑ l, (R l i)^2 ≤ L i * W i)
    (hτ : (∑ i, L i) + (∑ l, ∑ j, X l j ^ 2) ≤ τ)
    (hl : ∀ w : E, inner ℝ g w = 0 → (∀ i ∈ S, inner ℝ (b i) w = 0) →
      ξ * ‖w‖^2 ≤ (∑ i, W i * (inner ℝ (b i) w)^2) +
        ∑ l, (inner ℝ (a l) w)^2)

    (ha : ∀ w : E, inner ℝ g w = 0 → (∀ i ∈ S, inner ℝ (b i) w = 0) → ∀ l,
      (∑ i, R l i * inner ℝ (b i) w) + (∑ j, X l j * inner ℝ (a j) w) =
        inner ℝ (a l) w) :
    ((finrank ℝ E : ℝ) - 1 - τ - S.card) * ξ ≤
      (∑ i, if i ∈ S then 0 else W i) * N := by
  classical
  let u : Option S → E := fun t => t.elim g fun i => b i
  let U := Submodule.span ℝ (Set.range u)
  let K := Uᗮ
  let y := fun i => if i ∈ S then 0 else Real.sqrt (W i) • b i
  let r := fun l i => if i ∈ S then 0 else R l i / Real.sqrt (W i)
  have hu (w) (hw : w ∈ K) (o : Option S) : inner ℝ (u o) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self o)) hw
  have he (w) (hw : w ∈ K) (i : ι) (hi : i ∈ S) : inner ℝ (b i) w = 0 :=
    hu w hw (some ⟨i,hi⟩)
  have hy (w) (hw : w ∈ K) (i) :
      (inner ℝ (y i) w)^2 = W i * (inner ℝ (b i) w)^2 := by
    by_cases hi : i ∈ S
    · simp [y,hi,he w hw i hi]
    rw [show y i = Real.sqrt (W i) • b i from if_neg hi,real_inner_smul_left,
      mul_pow,Real.sq_sqrt (hW i hi).le]

  have hrw (w) (hw : w ∈ K) (l i) :
      r l i * inner ℝ (y i) w = R l i * inner ℝ (b i) w := by
    by_cases hi : i ∈ S
    · simp [r,hi,he w hw i hi]
    simp only [r,y,if_neg hi,real_inner_smul_left,← mul_assoc,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hW i hi)).ne']
  have ht := mixedTrace K y a r X hξ (by
    intro w hw
    simp only [hy w hw]
    exact hl w (hu w hw none) (he w hw)) (by
    intro w hw l
    simp only [hrw w hw]
    exact ha w (hu w hw none) (he w hw) l)
  have hy' : (∑ i, ‖y i‖^2) ≤ (∑ i, if i ∈ S then 0 else W i) * N := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [y,hi]
    simp only [y,if_neg hi,norm_smul,Real.norm_eq_abs,sq_abs,mul_pow,
      Real.sq_sqrt (hW i hi).le]
    exact mul_le_mul_of_nonneg_left (hb i) (hW i hi).le
  have hr' : (∑ i, ∑ l, (r l i)^2) ≤ ∑ i, L i := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simpa [r,hi] using hL i
    simp only [r,if_neg hi,div_pow,Real.sq_sqrt (hW i hi).le,← sum_div]
    exact (div_le_iff₀ (hW i hi)).mpr (hr i hi)

  have hτ' := (add_le_add_left hr' (∑ l, ∑ j, X l j ^ 2)).trans hτ
  have hm : finrank ℝ U ≤ S.card + 1 := by
    simpa only [Set.finrank,U,Fintype.card_option,Fintype.card_coe] using
      (finrank_range_le_card (R := ℝ) u)
  have heq : (finrank ℝ U : ℝ) + (finrank ℝ K : ℝ) = (finrank ℝ E : ℝ) := by
    exact_mod_cast U.finrank_add_finrank_orthogonal
  have hm' : (finrank ℝ U : ℝ) ≤ S.card + (1:ℝ) := by exact_mod_cast hm
  linarith only [ht,hy',mul_le_mul_of_nonneg_left hτ' hξ.le,
    mul_le_mul_of_nonneg_right hm' hξ.le,congrArg (· * ξ) heq]

end Spencer.Empirical

