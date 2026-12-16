module

public import Spencer.Global.R295.RankMinimum
public import Spencer.Global.R295.Descent

@[expose] public section

/-!
# Descent using the active dimension

Write k for the number of unsaturated coordinates. Their combined
resource is nv+1 and each supplies at most 0.295. Hence k−1 is at least
nv/0.295, the extra information needed in the trace argument.
-/

open Filter Set Topology Finset Module
noncomputable section
namespace Spencer.Global.R295

variable {n : ℕ} {lo hi : ℝ}
  (R : Profile) (P : RankBarrier lo hi) (A : Matrix (Fin n) (Fin n) ℝ)

theorem Profile.activeBudget (x : Fin n → ℝ) (hn : 0 < n) (hx : x ∈ cube n) :
    n * (R.value x * (1/0.295 - 1)) ≤
      (finrank ℝ (Space x) : ℝ) - 1 - n * R.value x := by
  have hmin : (finrank ℝ (Space x) : ℝ) * (1 - 0.295) ≤
      (finrank ℝ (Space x) : ℝ) - 1 - n * R.value x := by
    rw [R.accounting x hn hx, finrank_euclideanSpace]
    have h : (∑ _j : Active x, (1 - 0.295 : ℝ)) ≤ ∑ j : Active x, (1 - R.ρ (x j)) :=
      sum_le_sum fun j _ => sub_le_sub_left (R.bound (x j) (hx j)) 1
    simpa only [sum_const, card_univ, nsmul_eq_mul] using h
  linarith only [hmin]

theorem descendRank (hn : 0 < n) (ha : ∀ i j, |A i j| ≤ 1) (hlo : 0 < lo)
    (h0 : ∃ x ∈ cube n, R.value x ∈ Icc lo hi ∧
      (∀ i, P.ok (R.value x) (row A x i)) ∧ (∑ i, P.F (R.value x) (row A x i)) < 0) :
    ∃ x ∈ cube n, R.value x = lo ∧ (∀ i, P.ok lo (row A x i)) ∧
      (∑ i, P.F lo (row A x i)) < 0 := by
  obtain ⟨z,hz,hv,ho,hs⟩ := h0
  obtain ⟨x,hx,hneg,hm⟩ := P.min_exists (cube n) R.value (row A)
    (cube_compact n) R.cont_value (cont_row A) ⟨z,⟨hz,hv,ho⟩,hs⟩
  have hvx := hlo.trans_le hx.2.1.1
  have he : R.value x = lo := by
    apply le_antisymm _ hx.2.1.1
    by_contra! ht
    apply P.no_min (cube n) R.value (row A) hn x hx hneg hm ht (R.grad x) (R.vec A x)
      (R.positive_budget x hn hx.1 hvx) (R.activeBudget x hn hx.1) (R.vec_budget A x hn hx.1 ha)
    intro w
    exact ⟨R.line x w, by ext; simp [Profile.line], R.line_cube x hx.1 w,
      R.line_value x hn hx.1 w, R.line_row A x w⟩
  exact ⟨x,hx.1,he,he ▸ hx.2.2,by unfold RankBarrier.obj at hneg; rwa [he] at hneg⟩

end Spencer.Global.R295
