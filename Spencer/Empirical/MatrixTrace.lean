module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # A factorization estimate for simultaneous rank corrections

Let T be bounded below on K by √ξ. If the energy of Tw is bounded
above by a row energy on w and another on Tw, their squared row norms
control the dimension of K. Choosing preimages of an orthonormal basis
of T(K) avoids matrix inversion or diagonalizing the two terms. -/

open Finset Submodule Module
noncomputable section
namespace Spencer.Empirical

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ξ : ℝ}
    {K : Submodule ℝ E} {T : E →ₗ[ℝ] F}

/-- Bessel's inequality for a family that becomes orthonormal under T. -/
theorem preimageBessel {α : Type*} [Fintype α] (u : α → E) (hu : ∀ i, u i ∈ K)
    (ho : Orthonormal ℝ (fun i => T (u i))) (hξ : 0 < ξ)
    (hl : ∀ x ∈ K, ξ * ‖x‖^2 ≤ ‖T x‖^2) (b : E) :
    ξ * ∑ i, (inner ℝ b (u i))^2 ≤ ‖b‖^2 := by
  let c := fun i => inner ℝ b (u i)
  let z := ∑ i, c i • u i
  let s := ∑ i, (c i)^2
  have hz : z ∈ K := K.sum_mem (fun i _ => K.smul_mem _ (hu i))
  have he : inner ℝ b z = s := by
    simp only [z,inner_sum,real_inner_smul_right,c,s,pow_two]

  have hn : ‖T z‖^2 = s := by
    rw [← real_inner_self_eq_norm_sq]
    unfold z
    rw [map_sum]
    simp only [map_smul]
    simpa only [s,starRingEnd_apply,star_trivial,pow_two] using ho.inner_sum c c univ
  have hl' := hl z hz
  rw [hn] at hl'
  have hc := real_inner_mul_inner_self_le b z
  rw [he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hc
  change ξ * s ≤ _
  rcases lt_or_ge 0 s with hs | hs
  · apply (mul_le_mul_iff_left₀ hs).mp
    calc
      _ = ξ * (s * s) := mul_assoc _ _ _
      _ ≤ ξ * (‖b‖^2 * ‖z‖^2) := mul_le_mul_of_nonneg_left hc hξ.le
      _ = ‖b‖^2 * (ξ * ‖z‖^2) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hl' (sq_nonneg _)
  exact (mul_nonpos_of_nonneg_of_nonpos hξ.le hs).trans (sq_nonneg _)

variable [FiniteDimensional ℝ E]

/-- Trace bound with the cost of a factor through T charged in dimensions. -/
theorem factoredTrace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → E) (c : κ → F) (hξ : 0 < ξ)
    (hl : ∀ w ∈ K, ξ * ‖w‖^2 ≤ ‖T w‖^2)
    (hu : ∀ w ∈ K, ‖T w‖^2 ≤ (∑ i, (inner ℝ (b i) w)^2) +
      ∑ l, (inner ℝ (c l) (T w))^2) :

    (finrank ℝ K : ℝ) * ξ ≤ (∑ i, ‖b i‖^2) + ξ * ∑ l, ‖c l‖^2 := by
  classical
  let U := T.domRestrict K
  have hi : Function.Injective U := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := hl x x.property
    change ξ * ‖(x:E)‖^2 ≤ ‖U x‖^2 at h
    rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    by_contra hn
    have hne : (x:E) ≠ 0 := fun he => hn (Subtype.ext he)
    exact (not_lt_of_ge h) (mul_pos hξ (pow_pos (norm_pos_iff.mpr hne) _))
  let V := LinearMap.range U
  let e := stdOrthonormalBasis ℝ V
  choose x hx using fun i => LinearMap.mem_range.mp (e i).property
  let u : Fin (finrank ℝ V) → E := fun i => x i
  have hm (i) : u i ∈ K := (x i).property
  have ho : Orthonormal ℝ (fun i => T (u i)) := by
    have h : (fun i => T (u i)) = (fun i => (e i : F)) := funext hx
    rw [h]
    exact ⟨fun i => e.norm_eq_one i,fun _ _ hij => e.orthonormal.2 hij⟩
  have ht (l) : ∑ j, (inner ℝ (c l) (T (u j)))^2 ≤ ‖c l‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs,real_inner_comm (c l)] using
      (ho.sum_inner_products_le (s := univ) (c l))

  have hf : finrank ℝ V = finrank ℝ K := LinearMap.finrank_range_of_inj hi
  have hn (j) : ‖T (u j)‖ = 1 := ho.1 j
  calc
    _ = ξ * ∑ j, ‖T (u j)‖^2 := by simp [hn,hf,mul_comm]
    _ ≤ ξ * ∑ j, ((∑ i, (inner ℝ (b i) (u j))^2) +
        ∑ l, (inner ℝ (c l) (T (u j)))^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hu (u j) (hm j)) hξ.le
    _ ≤ _ := by
      rw [sum_add_distrib,mul_add]
      apply add_le_add
      · rw [sum_comm,mul_sum]
        exact sum_le_sum fun i _ => preimageBessel u hm ho hξ hl (b i)
      · rw [sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ht l) hξ.le

end Spencer.Empirical

