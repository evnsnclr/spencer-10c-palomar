module

public import Spencer.Global.Vertex

@[expose] public section

/-!
# A deterministic fourth-moment bound for small dimensions

With k columns left, the Gaussian fourth moment is an upper bound
for a coordinate after completing the remaining independent signs.
At least one choice for the next sign preserves the sum of those bounds.
-/
noncomputable section
namespace Spencer.Global.Fourth
open Finset

def budget (k y : ℝ) := y^4 + 6*k*y^2 + 3*k^2

lemma avg (y a k : ℝ) (ha : |a| ≤ 1) (hk : 0 ≤ k) :
    budget k (y+a) + budget k (y-a) ≤ 2 * budget (k+1) y := by
  have h₂ : a^2 ≤ 1 := by nlinarith [abs_le.mp ha |>.1, abs_le.mp ha |>.2]
  have h₄ : a^4 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (a^2)]
  unfold budget
  nlinarith [mul_le_of_le_one_right (sq_nonneg y) h₂, mul_le_of_le_one_right hk h₂]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)

theorem finish (ha : ∀ i j, |A i j| ≤ 1) (s : Finset (Fin n)) (y : Fin m → ℝ) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∑ i, (y i + ∑ j ∈ s, A i j * ε j)^4) ≤ ∑ i, budget s.card (y i) := by
  induction s using Finset.induction_on generalizing y with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [budget]⟩
  | @insert j s hj ih =>
    have hk : 0 ≤ (s.card : ℝ) := by positivity
    have hsum := sum_le_sum (s := (univ : Finset (Fin m)))
      (fun i _ => avg (y i) (A i j) (s.card : ℝ) (ha i j) hk)
    rw [sum_add_distrib, ← mul_sum] at hsum
    obtain ⟨t, ht, hcost⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
        (∑ i, budget s.card (y i + A i j * t)) ≤ ∑ i, budget (s.card + 1 : ℝ) (y i) := by
      by_cases h : (∑ i, budget s.card (y i + A i j)) ≤ ∑ i, budget (s.card + 1 : ℝ) (y i)
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        simp only [mul_neg, mul_one, ← sub_eq_add_neg]
        linarith
    obtain ⟨ε, hε, h⟩ := ih (fun i => y i + A i j * t)
    let ε' := Function.update ε j t
    refine ⟨ε', ?_, ?_⟩
    · intro k
      by_cases hkj : k = j
      · simpa [ε', hkj] using ht
      · simpa [ε', hkj] using hε k
    have he (i : Fin m) : (∑ k ∈ s, A i k * ε' k) = ∑ k ∈ s, A i k * ε k := by
      refine sum_congr rfl fun k hk' => ?_
      have hkj : k ≠ j := fun h => hj (h ▸ hk')
      simp [ε', hkj]
    simp only [sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, he]
    simpa only [ε', Function.update_self, add_assoc] using h.trans hcost

theorem fourth (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∑ i, (∑ j, A i j * ε j)^4) ≤ 3 * (m:ℝ) * n^2 := by
  obtain ⟨ε, hε, h⟩ := finish A ha univ (fun _ => 0)
  refine ⟨ε,hε,?_⟩
  simp [budget] at h
  linarith

theorem small (B : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |B i j| ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) (hn : 3 * (n:ℝ) ≤ C^4) : Good B (C * Real.sqrt n) := by
  obtain ⟨ε,hε,h⟩ := fourth B ha
  refine ⟨ε,hε,?_⟩
  intro i
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity : 0 ≤ C * Real.sqrt n)
  calc
    _ = (∑ j, B i j * ε j)^4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]
    _ ≤ ∑ k, (∑ j, B k j * ε j)^4 := single_le_sum
        (f := fun k => (∑ j, B k j * ε j)^4) (fun _ _ => by positivity) (mem_univ i)
    _ ≤ 3 * (n:ℝ) * n^2 := h
    _ ≤ C^4 * n^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]

end Spencer.Global.Fourth
