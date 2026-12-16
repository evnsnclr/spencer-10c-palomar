module

public import Spencer.Global.TiltExcluded
public import Spencer.Global.TiltTotal
public import Spencer.Global.Vertex

@[expose] public section

/-!
# Tilted terminal rounding on both sides of all rows

The common compensation for unused coordinate budget multiplies both
the total mass bound and the cost of excluding a signed row.
-/
open Set Finset
noncomputable section
namespace Spencer.Global.Tilt.Rule

open Round (sign)

variable {n : ℕ} (P : Rule) (h : Scalar P)

private def bad (x a : Fin n → ℝ) (Δ : ℝ) (ε : Fin n → Bool) :=
  if Δ < ∑ j, a j * sign (ε j) then P.mass x ε else 0

include h in
private theorem one_side (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (hb : (∑ j, P.budget (x j)) ≤ P.R) (Δ : ℝ) (hu : P.t₀ < P.alpha * (Δ - ∑ j, a j * x j)) :
    (∑ ε, bad P x a Δ ε) ≤ Real.exp (-P.Q (P.alpha * (Δ - ∑ j, a j * x j))) *
      Real.exp ((P.D + P.L) * (1 - (∑ j, P.budget (x j)) / P.R)) := by
  have he := P.excluded_weight h x a hx ha hb (Δ - ∑ j, a j * x j) hu.le
  rw [← Real.exp_add]
  simpa only [bad,mul_sub, sum_sub_distrib, sub_lt_sub_iff_right] using he

private def both (x a : Fin n → ℝ) (Δ : ℝ) (ε : Fin n → Bool) :=
  bad P x a Δ ε + bad P x (fun j => -a j) Δ ε

include h in
private theorem two_sides (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (hb : (∑ j, P.budget (x j)) ≤ P.R) (Δ : ℝ)
    (hu : P.t₀ < P.alpha * (Δ - ∑ j, a j * x j) ∧ P.t₀ < P.alpha * (Δ + ∑ j, a j * x j)) :
    (∑ ε, both P x a Δ ε) ≤ (Real.exp (-P.Q (P.alpha * (Δ - ∑ j, a j * x j))) +
      Real.exp (-P.Q (P.alpha * (Δ + ∑ j, a j * x j)))) *
      Real.exp ((P.D + P.L) * (1 - (∑ j, P.budget (x j)) / P.R)) := by
  unfold both
  rw [sum_add_distrib,add_mul]
  refine add_le_add (one_side P h x a hx ha hb Δ hu.1) ?_
  simpa only [neg_mul, sum_neg_distrib, sub_neg_eq_add] using
    one_side P h x (fun j => -a j) hx (fun j => by simpa using ha j) hb Δ
      (by simpa only [neg_mul,sum_neg_distrib,sub_neg_eq_add] using hu.2)

include h in
private theorem nonnegative_vertex (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, |A i j| ≤ 1) (x : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (hb : (∑ j, P.budget (x j)) ≤ P.R)
    (Δ : ℝ) (hu : ∀ i, P.t₀ < P.alpha * (Δ - ∑ j, A i j * x j) ∧
      P.t₀ < P.alpha * (Δ + ∑ j, A i j * x j))
    (hs : (∑ i, (Real.exp (-P.Q (P.alpha * (Δ - ∑ j, A i j * x j))) +
      Real.exp (-P.Q (P.alpha * (Δ + ∑ j, A i j * x j))))) < P.a) : Good A Δ := by
  by_contra fail
  have he (ε : Fin n → Bool) : P.mass x ε ≤ ∑ i, both P x (A i) Δ ε := by
    have hv : ∃ i, Δ < |∑ j, A i j * sign (ε j)| := by
      by_contra! he
      exact fail ⟨fun j => sign (ε j), fun j => by dsimp only [sign]; split <;> simp, he⟩
    obtain ⟨i,hi⟩ := hv
    have hnn (a : Fin n → ℝ) : 0 ≤ bad P x a Δ ε := by
      unfold bad
      split
      · exact P.mass_nonneg h x hx ε
      · exact le_rfl
    refine le_trans ?_ (single_le_sum (f := fun j => both P x (A j) Δ ε)
      (fun j _ => add_nonneg (hnn _) (hnn _)) (mem_univ i))
    rcases lt_abs.mp hi with hp | hm
    · exact le_add_of_le_of_nonneg (by simp [bad,hp]) (hnn _)
    · apply le_add_of_nonneg_of_le (hnn _)
      have hm' : Δ < -(∑ j, A i j * sign (ε j)) := by linarith
      simp [bad, neg_mul,sum_neg_distrib,hm']
  have hle := (total_weight P h x hx hb).trans (sum_le_sum (s := univ) (fun ε _ => he ε))
  rw [sum_comm] at hle
  have bound := hle.trans (sum_le_sum fun i _ => two_sides P h x (A i) hx (ha i) hb Δ (hu i))
  rw [← sum_mul] at bound
  exact (not_lt.mpr bound) (mul_lt_mul_of_pos_right hs (Real.exp_pos _))

include h in
/-- Column sign changes take an arbitrary point in the cube to the
nonnegative orthant. Undo the same changes on the rounded vertex. -/
theorem vertex
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |A i j| ≤ 1)
    (x : Fin n → ℝ) (hx : x ∈ cube n) (hb : (∑ j, P.budget (x j)) ≤ P.R)
    (Δ : ℝ) (hu : ∀ i, P.t₀ < P.alpha * (Δ - ∑ j, A i j * x j) ∧
      P.t₀ < P.alpha * (Δ + ∑ j, A i j * x j))
    (hs : (∑ i, (Real.exp (-P.Q (P.alpha * (Δ - ∑ j, A i j * x j))) +
      Real.exp (-P.Q (P.alpha * (Δ + ∑ j, A i j * x j))))) < P.a) : Good A Δ := by
  let s := fun j => if 0 ≤ x j then (1:ℝ) else -1
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => A i j * s j
  let z := fun j => |x j|
  have hz (j) : z j ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _, hx j⟩
  have hB (i j) : |B i j| ≤ 1 := by
    simp [B, abs_mul, show |s j| = 1 by unfold s; split <;> norm_num, ha i j]
  have he (i) : (∑ j, B i j * z j) = ∑ j, A i j * x j := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ x j
    · simp [B,z,s,hj,abs_of_nonneg hj]
    · simp [B,z,s,hj,abs_of_neg (not_le.mp hj)]
  have hb' : (∑ j, P.budget (z j)) ≤ P.R := by
    simpa only [z, Rule.budget, sq_abs] using hb
  obtain ⟨e,hε,hg⟩ := nonnegative_vertex P h B hB z hz hb' Δ (by simpa only [he] using hu)
    (by simpa only [he] using hs)
  refine ⟨fun j => s j * e j, ?_, ?_⟩
  · intro j
    rcases hε j with h|h <;> simp only [s,h] <;> split <;> norm_num
  · intro i
    simpa only [B, mul_assoc] using hg i

end Spencer.Global.Tilt.Rule
