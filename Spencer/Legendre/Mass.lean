module

public import Spencer.Legendre.Data
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The score and its free curvature denominator -/
open Finset Set
noncomputable section
namespace Spencer.Legendre.Barrier

variable {ι : Type*} [Fintype ι] (m : Barrier)

def mass (t : ι → ℝ) : ℝ := ∑ i, m.toBase.J (t i)

def total (t : ι → ℝ) : ℝ := ∑ i, m.p (t i)

def avg (t : ι → ℝ) : ℝ := (∑ i, m.h (t i)) / m.mass t

def score (t : ι → ℝ) : ℝ := ∑ i, m.toBase.Y (m.avg t) (t i)

def cost (v : ℝ) (y : ι → ℝ) : ℝ := m.score (fun i => y i / Real.sqrt v) / v

variable [Nonempty ι] {t : ι → ℝ}

theorem mass_pos (ht : ∀ i, m.a ≤ t i) : 0 < m.mass t :=
  sum_pos (fun i _ => m.J_pos (t i) (ht i)) univ_nonempty

theorem sum_B (ht : ∀ i, m.a ≤ t i) : (∑ i, m.toBase.B (m.avg t) (t i)) = 0 := by
  simp only [Base.B,Base.BF,sum_sub_distrib,← sum_mul]
  change (∑ i, m.h (t i)) - m.mass t * m.avg t = 0
  unfold avg
  rw [mul_div_cancel₀ _ (m.mass_pos ht).ne',sub_self]

theorem avg_mem (ht : ∀ i, m.a ≤ t i) : m.avg t ∈ Icc (-m.E) m.E := by
  have hp := m.mass_pos ht
  unfold avg
  constructor
  · rw [le_div_iff₀ hp,mul_comm]
    unfold mass
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_neg]
    exact (abs_le.mp (m.h_bound _ (ht i))).1
  · rw [div_le_iff₀ hp,mul_comm]
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun i _ => (abs_le.mp (m.h_bound _ (ht i))).2

omit [Nonempty ι] in
private theorem quadratic (t f : ι → ℝ) (r e : ℝ) :
    (∑ i, m.toBase.YF r (t i) (f i)) =
      (∑ i, m.toBase.YF e (t i) (f i)) +
        (∑ i, m.toBase.BF e (t i) (f i)) * (r-e) -
        (∑ i, (f i + m.j (t i))) * (r-e)^2 / 2 := by
  rw [sum_mul,sum_mul,sum_div,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold Base.YF Base.BF; ring

private theorem square_bound (x y z : ℝ) (hz : 0 < z) :
    y*x - z*x^2/2 ≤ y^2/(2*z) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*z)]
  linarith only [sq_nonneg (y-z*x)]

theorem score_le (ht : ∀ i, m.a ≤ t i) (e : ℝ) (f : ι → ℝ) (hf : ∀ i, m.p (t i) ≤ f i) :
    m.score t ≤ (∑ i, m.toBase.YF e (t i) (f i)) +
      (∑ i, m.toBase.BF e (t i) (f i))^2 / (2*(∑ i, (f i + m.j (t i)))) := by
  have hp : 0 < ∑ i, (f i + m.j (t i)) :=
    (m.mass_pos ht).trans_le (sum_le_sum fun i _ => add_le_add_left (hf i) _)
  have he := m.avg_mem ht
  have h₁ : 0 < 1 - m.avg t := by linarith [m.E_small,he.2]
  have h₂ : 0 < 1 + m.avg t := by linarith [m.E_small,he.1]
  have h₃ : 0 < 1 - (m.avg t)^2/2 := by linarith only [mul_pos h₁ h₂]
  calc
    _ ≤ ∑ i, m.toBase.YF (m.avg t) (t i) (f i) := by
      refine sum_le_sum fun i _ => ?_
      unfold Base.Y Base.YF
      linarith only [mul_nonneg (sub_nonneg.mpr (hf i)) h₃.le]
    _ ≤ _ := by
      rw [m.quadratic t f (m.avg t) e,add_sub_assoc]
      exact add_le_add le_rfl (square_bound _ _ _ hp)

theorem score_lower (ht : ∀ i, m.a ≤ t i) : (∑ i, m.toBase.Y 0 (t i)) ≤ m.score t := by
  have he := m.quadratic t (fun i => m.p (t i)) 0 (m.avg t)
  have hb := m.sum_B ht
  unfold Base.B at hb
  rw [hb,zero_mul,add_zero] at he
  exact he.le.trans (sub_le_self _ (div_nonneg
    (mul_nonneg (m.mass_pos ht).le (sq_nonneg _)) (by norm_num)))

omit [Nonempty ι] in
theorem score_le_total (ht : ∀ i, m.a ≤ t i) : m.score t ≤ m.total t := by
  refine sum_le_sum fun i _ => ?_
  have hl := m.dual _ (ht i)
  have hx := m.J_pos _ (ht i)
  have hs := sq_nonneg (m.h (t i) - m.avg t * m.toBase.J (t i))
  apply (mul_le_mul_iff_left₀ hx).mp
  unfold Base.Y Base.YF
  unfold Base.J at *
  linarith only [hl,hs]

end Spencer.Legendre.Barrier
