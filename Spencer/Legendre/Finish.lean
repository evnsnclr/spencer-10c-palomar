module

public import Spencer.Legendre.Descent
public import Spencer.Legendre.RoundShift
public import Spencer.Legendre.Weighted
public import Spencer.Closing.Fourth
public import Spencer.Linear.Nearest
public import Spencer.Linear.Columns
public import Spencer.Global.R295.Coord

@[expose] public section

/-! # A reusable closing step for empirical early barriers -/
open Set Finset
noncomputable section
namespace Spencer.Legendre.Barrier
open Global.R295

variable {n : ℕ} (m : Barrier) (hr : m.rule = rule295Vertex)
  (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
  {C v : ℝ}

include hr in
theorem finish (hn : 11 ≤ n) (ha : ∀ i j, |A i j| ≤ 1) (hu : u ∈ cube n)
    (hC : 2 ≤ C) (hv : 0.65/(n:ℝ) ≤ v)
    (h₀ : m.a ≤ C*√Round.gamma/√v) (hp : 2*m.p (C*√Round.gamma/√v) < v)
    (hstart : v < R.value u → ∃ z ∈ cube n, R.value z = v ∧
      (∀ i, m.a ≤ margins (C*√Round.gamma) (shifted A u z) i / √v) ∧
      m.cost v (margins (C*√Round.gamma) (shifted A u z)) < n) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - u j)| ≤ C*√(n:ℝ) := by
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hlow : 0 < 0.65/(n:ℝ) := by positivity
  rcases le_total (R.value u) (0.65/(n:ℝ)) with hs|hs
  · obtain ⟨ε,hε,he⟩ := nearest R A ha u hu hn hs
    have hh : (3 : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt (by norm_num) (by positivity) |>.mpr
      linarith
    exact ⟨ε,hε,fun i => (he i).trans (by nlinarith)⟩
  have hd : ∃ z ∈ cube n, R.value z ∈ Icc (0.65/(n:ℝ)) v ∧
      (∀ i, m.a ≤ margins (C*√Round.gamma) (shifted A u z) i / √(R.value z)) ∧
      m.cost (R.value z) (margins (C*√Round.gamma) (shifted A u z)) < n := by
    rcases le_or_gt (R.value u) v with h|h
    · obtain ⟨ho,hc⟩ := m.zero_entrance (show 0 < n by omega) (hlow.trans_le hs) h h₀ hp
      have he : margins (C*√Round.gamma) (shifted A u u) =
          (fun _ : Bool × Fin n => C*√Round.gamma) := by
        funext i
        simp [margins]
      exact ⟨u,hu,⟨hs,h⟩,by rw [he]; exact fun _ => ho,by rw [he]; exact hc⟩
    obtain ⟨z,hz,he,ho,hc⟩ := hstart h
    exact ⟨z,hz,by rw [he]; exact ⟨hv,le_rfl⟩,by rw [he]; exact ho,by rw [he]; exact hc⟩
  obtain ⟨x,hx,he,ho,hc⟩ := m.descend R A u _ (by omega) ha hlow hd
  exact m.round_shift hr R A u C (by omega) ha x hx he ho hc


/- The early phase is only needed for orders at least eighteen. -/
include hr in
theorem square (hC : 2 ≤ C) (hfour : (52:ℝ) ≤ C^4)
    (hv : 0.65 ≤ 18*v)
    (h₀ : m.a ≤ C*√Round.gamma/√v) (hp : 2*m.p (C*√Round.gamma/√v) < v)
    (hearly : ∀ {k : ℕ}, 18 ≤ k → ∀ B : Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, |B i j| ≤ 1) → ∀ y ∈ cube k, v < R.value y →
      ∃ z ∈ cube k, R.value z = v ∧
        (∀ i, m.a ≤ margins (C*√Round.gamma) (shifted B y z) i / √v) ∧
        m.cost v (margins (C*√Round.gamma) (shifted B y z)) < k) (k : ℕ) :
    Linear.Bound k k (C*√(k:ℝ)) := by
  intro B hb y hy
  by_cases hl : 18 ≤ k
  · have hk : (18:ℝ) ≤ k := by exact_mod_cast hl
    have hlow : 0.65/(k:ℝ) ≤ v := by
      rw [div_le_iff₀ (by linarith : 0 < (k:ℝ))]
      nlinarith
    exact m.finish hr R B y (by omega) hb hy hC hlow h₀ hp (hearly hl B hb y hy)
  have hk : (k:ℝ) ≤ 17 := by exact_mod_cast (show k ≤ 17 by omega)
  exact Linear.fourthBound B hb y hy (by linarith) (by linarith)

end Spencer.Legendre.Barrier
