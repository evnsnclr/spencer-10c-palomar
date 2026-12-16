module

public import Spencer.Legendre.Endpoint
public import Spencer.Linear.Descent
public import Spencer.Linear.Vertex
public import Spencer.Global.R295.TiltVertex

@[expose] public section

/-! # Rounding at the cutoff resource with an arbitrary offset -/
open Finset
noncomputable section
namespace Spencer.Legendre.Barrier
open Global.R295 Global.Tilt

theorem round_shift {n : ℕ} (m : Barrier) (hr : m.rule = rule295Vertex)
    (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (C : ℝ) (hn : 0 < n) (ha : ∀ i j, |A i j| ≤ 1) (x : Fin n → ℝ)
    (hx : x ∈ cube n) (hv : R.value x = 0.65 / (n : ℝ))
    (ht : ∀ i, m.a ≤ margins (C * √Round.gamma) (shifted A u x) i / √(0.65 / (n : ℝ)))
    (hc : m.cost (0.65 / (n : ℝ)) (margins (C * √Round.gamma) (shifted A u x)) < n) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - u j)| ≤ C * √(n : ℝ) := by
  have hm := m.endpoint C hn (fun i => (∑ j, A i j * x j) - ∑ j, A i j * u j)
    (by simp only [mul_sub]; exact ht)
    (by simp only [mul_sub]; exact hc)
  rw [hr] at hm
  have hsum : (∑ j, R.ρ (x j)) = rule295.R := by
    have hn' : 0 < (n : ℝ) := by positivity
    unfold Profile.value at hv
    rw [div_eq_iff hn'.ne', div_mul_cancel₀ _ hn'.ne'] at hv
    change (∑ j, R.ρ (x j)) = 1 + 0.65
    linarith
  have hb : (∑ j, rule295.budget (x j)) ≤ rule295.R := by
    rw [← hsum]
    exact sum_le_sum fun j _ => R.lower (x j) (hx j)
  obtain ⟨ε,hε,he⟩ := rule295.vertexShift scalar295 A ha x hx hb
    (C * √(n : ℝ)) (fun i => ∑ j, A i j * u j) hm.1 hm.2
  refine ⟨ε,hε,fun i => ?_⟩
  simpa only [mul_sub, sum_sub_distrib] using he i

end Spencer.Legendre.Barrier
