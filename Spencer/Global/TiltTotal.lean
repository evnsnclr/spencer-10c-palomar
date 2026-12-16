module

public import Spencer.Global.TiltData
public import Spencer.Global.Total

@[expose] public section

/-!
# Total vertex weight for exponential tilting

Use the product trial law and its first two distance moments. The coordinate
estimate is linearized at the actual total mean displacement, so zero budgets
and forced signs need no separate treatment when summing the bound.
The gain from unused budget is retained in the exponent.
-/
noncomputable section
open Finset Set
namespace Spencer.Global.Tilt.Rule

open Round (dist sign)
open Round.Total (law avg avg_sum avg_sq law_sum step exp_average)
variable {n : ℕ} (P : Rule)

def trial (x : Fin n → ℝ) (i : Fin n) := P.prob (x i)
def score (x : Fin n → ℝ) (ε : Fin n → Bool) :=
  -P.f (dist x ε) + ∑ i, P.gain (x i) (ε i)

lemma trial_sum (x : Fin n → ℝ) (i : Fin n) : (∑ b, P.trial x i b) = 1 := by
  simp [trial, prob, q]

lemma avg_dist (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (i : Fin n) :
    avg (P.trial x) (step x) i = P.mean (x i) := by
  have h1 : 0 ≤ 1 - x i := by linarith [(hx i).2]
  have h2 : -1 - x i ≤ 0 := by linarith [(hx i).1]
  simp only [avg, Fintype.sum_bool, trial, prob, step, sign, if_true, Bool.false_eq_true,
    if_false, abs_of_nonneg h1, abs_of_nonpos h2]
  unfold q p mean d z
  ring

lemma var_dist (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (i : Fin n) :
    avg (P.trial x) (fun j b ↦ (step x j b)^2) i - (P.mean (x i))^2 = P.variance (x i) := by
  have h1 : 0 ≤ 1 - x i := by linarith [(hx i).2]
  have h2 : -1 - x i ≤ 0 := by linarith [(hx i).1]
  simp only [avg, Fintype.sum_bool, trial, prob, step, sign, if_true, Bool.false_eq_true,
    if_false, abs_of_nonneg h1, abs_of_nonpos h2]
  unfold variance q p mean d z
  ring

lemma avg_gain (x : Fin n → ℝ) (i : Fin n) :
    avg (P.trial x) (fun j ↦ P.gain (x j)) i = P.gainMean (x i) := by
  rw [avg, Fintype.sum_bool]
  rfl

lemma avg_score (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    (∑ ε, law (P.trial x) ε * P.score x ε) =
      P.D - P.lam * ((∑ i, P.mean (x i))^2 + ∑ i, P.variance (x i)) +
      P.mu * (∑ i, P.mean (x i)) + ∑ i, P.gainMean (x i) := by
  have h1 := avg_sum (P.trial_sum x) (step x)
  have h2 := avg_sq (P.trial_sum x) (step x)
  have hg := avg_sum (P.trial_sum x) (fun j ↦ P.gain (x j))
  simp_rw [P.avg_dist x hx] at h1 h2
  simp_rw [P.var_dist x hx] at h2
  simp_rw [P.avg_gain] at hg
  calc
    _ = ∑ ε, (P.D * law (P.trial x) ε - P.lam * (law (P.trial x) ε * (dist x ε)^2) +
        P.mu * (law (P.trial x) ε * dist x ε) +
        law (P.trial x) ε * ∑ j, P.gain (x j) (ε j)) := by
      apply Finset.sum_congr rfl
      intro ε _
      unfold score f
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, law_sum (P.trial_sum x), mul_one, hg]
      change (∑ ε, law (P.trial x) ε * dist x ε) = _ at h1
      change (∑ ε, law (P.trial x) ε * (dist x ε)^2) = _ at h2
      rw [h1,h2]

lemma avg_score_lower (h : Scalar P) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (hb : (∑ i, P.budget (x i)) ≤ P.R) :
    -P.L + (P.D+P.L)*(1-(∑ i, P.budget (x i))/P.R) ≤ ∑ ε, law (P.trial x) ε * P.score x ε := by
  rw [P.avg_score x hx]
  let S := ∑ i, P.mean (x i)
  have hc := Finset.sum_le_sum (s := univ) (fun i _ ↦ h.coordinate (hx i) S)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← Finset.sum_mul] at hc
  have hu : S^2 * (∑ i, P.budget (x i)) / P.R ≤ S^2 :=
    (div_le_iff₀ h.R_pos).mpr (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have hw := mul_le_mul_of_nonneg_left hu h.lam_pos.le
  dsimp [S] at hc hw
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hc, hw]

lemma trial_nonneg (h : Scalar P) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (ε : Fin n → Bool) : 0 ≤ law (P.trial x) ε :=
  Finset.prod_nonneg (fun i _ ↦ h.prob_nonneg (hx i) (ε i))

lemma pointwise (h : Scalar P) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (ε : Fin n → Bool) :
    law (P.trial x) ε * Real.exp (P.score x ε) ≤ P.mass x ε := by
  calc
    _ = Real.exp (-P.f (dist x ε)) *
        ∏ j, (P.prob (x j) (ε j) * Real.exp (P.gain (x j) (ε j))) := by
      rw [score,Real.exp_add,Real.exp_sum,Finset.prod_mul_distrib]
      unfold law trial
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun j _ ↦
        mul_nonneg (h.prob_nonneg (hx j) _) (Real.exp_pos _).le)
          (fun j _ ↦ h.wt_lower (hx j) (ε j))) (Real.exp_pos _).le

end Spencer.Global.Tilt.Rule

namespace Spencer.Global.Tilt
open Round.Total (law law_sum exp_average)

/-- Jensen lower bound for the terminal weight on the entire discrete cube. -/
theorem total_weight (P : Rule) (h : Scalar P) {n : ℕ}
    (x : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (hb : (∑ j, P.budget (x j)) ≤ P.R) :
    P.a * Real.exp ((P.D+P.L)*(1-(∑ j, P.budget (x j))/P.R)) ≤ ∑ ε, P.mass x ε := by
  refine (mul_le_mul_of_nonneg_right h.a_exp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine (exp_average (law (P.trial x)) (P.score x) _ (P.trial_nonneg h x hx)
    (law_sum (P.trial_sum x)) (P.avg_score_lower h x hx hb)).trans ?_
  exact Finset.sum_le_sum fun ε _ ↦ P.pointwise h x hx ε

end Spencer.Global.Tilt
