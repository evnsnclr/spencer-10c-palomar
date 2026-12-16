module

public import Spencer.Global.Fourth

@[expose] public section

/-!
# A fourth-moment bound for fractional targets

The two choices at column j have weights (1+zⱼ)/2 and (1-zⱼ)/2.
To keep a deterministic induction, charge one extra unit to the remaining
fourth moment for each variable. This absorbs the term involving the
third centered moment in the one-step expansion.
-/
noncomputable section
namespace Spencer.Linear
open Finset

namespace Small

def budget (k y : ℝ) := y^4 + 6*k*y^2 + 3*k^2 + k

lemma sq_le {x : ℝ} (h : |x| ≤ 1) : x^2 ≤ 1 := by
  nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]

lemma avg (y a z k : ℝ) (ha : |a| ≤ 1) (hz : |z| ≤ 1) (hk : 0 ≤ k) :
    (1+z) * budget k (y+a*(1-z)) + (1-z) * budget k (y+a*(-1-z)) ≤
      2 * budget (k+1) y := by
  let v := a^2 * (1-z^2)
  have ha' := sq_le ha
  have hz' := sq_le hz
  have hv : 0 ≤ v := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz')
  have hvz : v ≤ 1-z^2 := mul_le_of_le_one_left (sub_nonneg.mpr hz') ha'
  have hv1 : v ≤ 1 := by linarith [sq_nonneg z]
  have hav : (a*v)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) ha').trans
      (by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)])
  have h₄ : a^4 * ((1-z^2) * (1+3*z^2)) ≤ 4/3 := by
    have ha₄ : a^4 ≤ 1 := by nlinarith [sq_nonneg a]
    have hpos : 0 ≤ (1-z^2) * (1+3*z^2) :=
      mul_nonneg (sub_nonneg.mpr hz') (by positivity)
    refine (mul_le_of_le_one_left hpos ha₄).trans ?_
    nlinarith only [sq_nonneg (3*z^2-1)]
  have hh : 6*y^2*v - 8*y*a*v*z ≤ 6*y^2+8/3 := by
    linarith only [sq_nonneg (3*y*z+2*a*v),hav,mul_le_mul_of_nonneg_left hvz (sq_nonneg y)]
  have he := mul_le_of_le_one_right hk hv1
  unfold budget
  dsimp [v] at hh he
  linarith only [hh,he,h₄]

lemma choose_sign {u v w z : ℝ} (hz : |z| ≤ 1)
    (h : (1+z)*u + (1-z)*v ≤ 2*w) : u ≤ w ∨ v ≤ w := by
  by_contra! h'
  rcases lt_or_eq_of_le (abs_le.mp hz).2 with ht|ht
  · linarith only [h,mul_lt_mul_of_pos_left h'.2 (sub_pos.mpr ht),
      mul_le_mul_of_nonneg_left h'.1.le (show 0 ≤ 1+z by linarith [(abs_le.mp hz).1])]
  · rw [ht] at h
    linarith

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)

theorem finish (ha : ∀ i j, |A i j| ≤ 1) (z : Fin n → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (s : Finset (Fin n)) (y : Fin m → ℝ) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∑ i, (y i + ∑ j ∈ s, A i j * (ε j - z j))^4) ≤ ∑ i, budget s.card (y i) := by
  induction s using Finset.induction_on generalizing y with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [budget]⟩
  | @insert j s hj ih =>
    have hk : 0 ≤ (s.card : ℝ) := by positivity
    have hsum := sum_le_sum (s := (univ : Finset (Fin m)))
      (fun i _ => avg (y i) (A i j) (z j) (s.card : ℝ) (ha i j) (hz j) hk)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
    obtain ⟨t, ht, hcost⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
        (∑ i, budget s.card (y i + A i j * (t - z j))) ≤
          ∑ i, budget (s.card + 1 : ℝ) (y i) := by
      rcases choose_sign (hz j) hsum with h|h
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨-1, Or.inr rfl, h⟩
    obtain ⟨ε, hε, h⟩ := ih (fun i => y i + A i j * (t - z j))
    let ε' := Function.update ε j t
    refine ⟨ε', ?_, ?_⟩
    · intro k
      by_cases hkj : k = j
      · simpa [ε', hkj] using ht
      · simpa [ε', hkj] using hε k
    have he (i : Fin m) : (∑ k ∈ s, A i k * (ε' k - z k)) =
        ∑ k ∈ s, A i k * (ε k - z k) := by
      refine sum_congr rfl fun k hk' => ?_
      have hkj : k ≠ j := fun h => hj (h ▸ hk')
      simp [ε', hkj]
    simp only [sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, he]
    simpa only [ε', Function.update_self, add_assoc] using h.trans hcost

theorem fourth (ha : ∀ i j, |A i j| ≤ 1) (z : Fin n → ℝ) (hz : ∀ j, |z j| ≤ 1) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∑ i, (∑ j, A i j * (ε j - z j))^4) ≤ (m:ℝ) * (3*n^2+n) := by
  obtain ⟨ε, hε, h⟩ := finish A ha z hz univ (fun _ => 0)
  refine ⟨ε,hε,?_⟩
  simpa [budget, mul_add] using h

end Small

theorem small {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |A i j| ≤ 1)
    (z : Fin n → ℝ) (hz : ∀ j, |z j| ≤ 1) (hn : n ≤ 10) {C : ℝ} (hC : 2.7 ≤ C) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - z j)| ≤ C * Real.sqrt n := by
  obtain ⟨ε,hε,h⟩ := Small.fourth A ha z hz
  have hc : 0 ≤ C := by linarith
  have hn' : (n:ℝ) ≤ 10 := by exact_mod_cast hn
  have hk : 3*(n:ℝ)+1 ≤ C^4 := by
    linarith only [hn',pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) hC 4]
  refine ⟨ε,hε,?_⟩
  intro i
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity : 0 ≤ C * Real.sqrt n)
  calc
    _ = (∑ j, A i j * (ε j - z j))^4 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]
    _ ≤ ∑ k, (∑ j, A k j * (ε j - z j))^4 := single_le_sum
        (f := fun k => (∑ j, A k j * (ε j - z j))^4) (fun _ _ => by positivity) (mem_univ i)
    _ ≤ (n:ℝ) * (3*n^2+n) := h
    _ = (3*(n:ℝ)+1) * n^2 := by ring
    _ ≤ C^4 * n^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]

end Spencer.Linear
