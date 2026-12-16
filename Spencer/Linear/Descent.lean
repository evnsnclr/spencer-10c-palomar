module

public import Spencer.Global.R295.RankDescent
public import Spencer.Global.R295.TerminalLate

@[expose] public section

/-! # The same rank descent for row functions with a fixed offset -/
open Filter Set Topology Finset Module
noncomputable section
namespace Spencer.Global.R295

variable {n : ℕ} {lo hi : ℝ}
  (R : Profile) (P : RankBarrier lo hi) (A : Matrix (Fin n) (Fin n) ℝ)
  (u : Fin n → ℝ)

def shifted (x : Fin n → ℝ) (i : Fin n) := row A x i - row A u i

@[simp] theorem shifted_at_center (i : Fin n) : shifted A u u i = 0 := sub_self _

theorem cont_shifted (i : Fin n) : Continuous (fun x => shifted A u x i) :=
  (cont_row A i).sub continuous_const

theorem line_shifted (x : Fin n → ℝ) (w : Profile.Space x) (i : Fin n) (t : ℝ) :
    shifted A u (R.line x w t) i = shifted A u x i + t * inner ℝ (R.vec A x i) w := by
  simp only [shifted, R.line_row]
  ring

theorem descendShift (hn : 0 < n) (ha : ∀ i j, |A i j| ≤ 1) (hlo : 0 < lo)
    (h0 : ∃ x ∈ cube n, R.value x ∈ Icc lo hi ∧
      (∀ i, P.ok (R.value x) (shifted A u x i)) ∧ (∑ i, P.F (R.value x) (shifted A u x i)) < 0) :
    ∃ x ∈ cube n, R.value x = lo ∧ (∀ i, P.ok lo (shifted A u x i)) ∧
      (∑ i, P.F lo (shifted A u x i)) < 0 := by
  obtain ⟨z,hz,hv,ho,hs⟩ := h0
  obtain ⟨x,hx,hneg,hm⟩ := P.min_exists (cube n) R.value (shifted A u)
    (cube_compact n) R.cont_value (cont_shifted A u) ⟨z,⟨hz,hv,ho⟩,hs⟩
  have hvx := hlo.trans_le hx.2.1.1
  have he : R.value x = lo := by
    apply le_antisymm _ hx.2.1.1
    by_contra! ht
    apply P.no_min (cube n) R.value (shifted A u) hn x hx hneg hm ht (R.grad x) (R.vec A x)
      (R.positive_budget x hn hx.1 hvx) (R.activeBudget x hn hx.1) (R.vec_budget A x hn hx.1 ha)
    intro w
    exact ⟨R.line x w, by ext; simp [Profile.line], R.line_cube x hx.1 w,
      R.line_value x hn hx.1 w, line_shifted R A u x w⟩
  exact ⟨x,hx.1,he,he ▸ hx.2.2,by unfold RankBarrier.obj at hneg; rwa [he] at hneg⟩

end Spencer.Global.R295

