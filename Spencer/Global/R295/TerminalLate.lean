module

public import Spencer.Global.R295.Terminal
public import Spencer.Global.R295.TerminalEnd
public import Spencer.Global.R295.RankDescent
public import Spencer.Global.Vertex

@[expose] public section

/-! # Reaching a vertex from the rank-sensitive terminal barrier -/

open Set Finset
noncomputable section
namespace Spencer.Global.R295

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

theorem RankMargin.late (m : RankMargin) (R : Profile)
    (hn : 0 < n) (ha : ∀ i j, |A i j| ≤ 1) (C v : ℝ) (hv : 0.65 / (n : ℝ) ≤ v)
    (x : Fin n → ℝ) (hx : x ∈ cube n) (hvx : R.value x = v)
    (ho : ∀ i, m.OK (C * Real.sqrt Round.gamma) v (row A x i))
    (hs : (∑ i, m.F (C * Real.sqrt Round.gamma) v (row A x i)) < 0) :
    Good A (C * Real.sqrt n) := by
  let s := 0.65 / (n : ℝ)
  have hpos : 0 < s := by unfold s; positivity
  let P := m.barrier (C * Real.sqrt Round.gamma) s v hpos
  obtain ⟨z,hz,hsz,hOK,hneg⟩ := descendRank R P A hn ha hpos
    ⟨x,hx,by rw [hvx]; exact ⟨hv,le_rfl⟩, by rw [hvx]; exact ho, by rw [hvx]; exact hs⟩
  obtain ⟨hm,hr⟩ := m.rounding_endpoint C hn A z hOK hneg
  exact m.rule.vertex R hn A ha z hz hsz _ hm hr

end Spencer.Global.R295
