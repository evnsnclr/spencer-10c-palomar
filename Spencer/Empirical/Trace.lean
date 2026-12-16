module

public import Spencer.Empirical.Params
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Trace obstruction for a barrier minimum

Gu's dimension argument admits a cutoff-dependent affine bound on
the contribution of each row. We use Bessel's inequality on the space
perpendicular to the resource gradient and all discarded rows.
-/

open Module Submodule Finset
noncomputable section
namespace Spencer.Empirical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

private theorem rankTraceOn (K : Submodule ℝ E) (b : Fin n → E) (c : Fin n → ℝ)
    (ξ q : ℝ) (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, ‖b i‖ ^ 2 ≤ q)
    (h : ∀ w ∈ K, ξ * ‖w‖ ^ 2 ≤ ∑ i, c i * (inner ℝ (b i) w) ^ 2) :
    (finrank ℝ K : ℝ) * ξ ≤ (∑ i, c i) * q := by
  let e := stdOrthonormalBasis ℝ K
  let u : Fin (finrank ℝ K) → E := fun j => e j
  have ho : Orthonormal ℝ u := ⟨fun j => e.norm_eq_one j, fun _ _ hij => e.orthonormal.2 hij⟩
  calc
    (finrank ℝ K : ℝ) * ξ = ∑ j, ξ * ‖u j‖ ^ 2 := by simp [ho.1]
    _ ≤ ∑ j, ∑ i, c i * (inner ℝ (b i) (u j)) ^ 2 :=
      sum_le_sum fun j _ => h (u j) (e j).property
    _ = ∑ i, c i * ∑ j, (inner ℝ (b i) (u j)) ^ 2 := by
      rw [sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ (∑ i, c i) * q := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hc i)
      apply le_trans _ (hb i)
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (b i)] using
        (ho.sum_inner_products_le (s := univ) (b i))

/-- Bound the weighted Hessian trace after setting two linear functionals
and a finite list of row functionals to zero. -/
theorem rankTraceCut (g l : E) (b : Fin n → E) (W : Fin n → ℝ)
    (S : Finset (Fin n)) (ξ q : ℝ) (hξ : 0 < ξ)
    (hb : ∀ i, ‖b i‖ ^ 2 ≤ q)
    (h : ∀ w : E, inner ℝ g w = 0 → inner ℝ l w = 0 → (∀ i ∈ S, inner ℝ (b i) w = 0) →
      ξ * ‖w‖ ^ 2 ≤ ∑ i, W i * (inner ℝ (b i) w) ^ 2) :
    ((finrank ℝ E : ℝ) - 2 - S.card) * ξ ≤
      (∑ i, if i ∈ S then 0 else max 0 (W i)) * q := by
  classical
  let u : Option (Option S) → E := fun o => o.elim g (fun p => p.elim l (fun i => b i))
  let K := Submodule.span ℝ (Set.range u)
  have hr : finrank ℝ K ≤ S.card + 1 + 1 := by
    simpa only [Set.finrank, K, Fintype.card_option, Fintype.card_coe] using
      (finrank_range_le_card (R := ℝ) u)
  have hr' : (finrank ℝ E : ℝ) - 2 - S.card ≤ (finrank ℝ Kᗮ : ℝ) := by
    have h1 : (finrank ℝ K : ℝ) + (finrank ℝ Kᗮ : ℝ) = (finrank ℝ E : ℝ) := by
      exact_mod_cast K.finrank_add_finrank_orthogonal
    have h2 : (finrank ℝ K : ℝ) ≤ (S.card : ℝ) + 1 + 1 := by exact_mod_cast hr
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right hr' hξ.le)
  refine rankTraceOn Kᗮ b _ ξ q (fun i => ?_) hb ?_
  · split <;> simp
  intro w hw
  have hu (o : Option (Option S)) : inner ℝ (u o) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self o)) hw
  have he (i : Fin n) (hi : i ∈ S) : inner ℝ (b i) w = 0 := hu (some (some ⟨i,hi⟩))
  apply le_trans (h w (hu none) (hu (some none)) he)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [he i hi]
  · rw [if_neg hi]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)


/-- Extract a simultaneous tangent when fewer than k−2 rows are fixed. -/
theorem survivor (G M : E) (b : Fin n → E) (fixed : Fin n → Prop)
    [DecidablePred fixed] (N : ℝ) (hb : ∀ i, ‖b i‖ ^ 2 ≤ N)
    (h : ((univ.filter fixed).card : ℝ) < finrank ℝ E - (2:ℝ)) :
    ∃ w : E, w ≠ 0 ∧ inner ℝ G w = 0 ∧ inner ℝ M w = 0 ∧
      ∀ i, fixed i → inner ℝ (b i) w = 0 := by
  classical
  by_contra hn
  have hc := rankTraceCut G M b (fun _ => 0) (univ.filter fixed) 1 N
    (by norm_num) hb (by
      intro w hw hw' ho
      have hw0 : w = 0 := by
        by_contra ne
        exact hn ⟨w,ne,hw,hw',fun i hi => ho i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
      simp [hw0])
  simp only [max_self,ite_self,sum_const_zero,zero_mul,mul_one] at hc
  linarith

end Spencer.Empirical
