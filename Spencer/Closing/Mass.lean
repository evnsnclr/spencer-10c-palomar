module

public import Spencer.Closing.Data
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The homogeneous terminal objective -/
open Finset Set
noncomputable section
namespace Spencer.Closing.Barrier

variable {ι : Type*} [Fintype ι] (m : Barrier)

def mass (t : ι → ℝ) : ℝ := ∑ i, m.p (t i)

def avg (t : ι → ℝ) : ℝ := (∑ i, m.p (t i) * m.q (t i)) / m.mass t

def score (t : ι → ℝ) : ℝ := ∑ i, m.toBase.Y (m.avg t) (t i)

def cost (v : ℝ) (y : ι → ℝ) : ℝ := m.score (fun i => y i / Real.sqrt v) / v

variable [Nonempty ι] {t : ι → ℝ}

theorem mass_pos (ht : ∀ i, m.a ≤ t i) : 0 < m.mass t :=
  sum_pos (fun i _ => m.p_pos (t i) (ht i)) univ_nonempty

theorem sum_B (ht : ∀ i, m.a ≤ t i) : (∑ i, m.toBase.B (m.avg t) (t i)) = 0 := by
  simp only [Base.B,mul_sub,sum_sub_distrib,← sum_mul]
  change (∑ i, m.p (t i) * m.q (t i)) - m.mass t * m.avg t = 0
  unfold avg
  rw [mul_div_cancel₀ _ (m.mass_pos ht).ne',sub_self]


theorem avg_mem (ht : ∀ i, m.a ≤ t i) : m.avg t ∈ Icc (-m.E) m.E := by
  have hp := m.mass_pos ht
  unfold avg
  constructor
  · rw [le_div_iff₀ hp,mul_comm]
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (abs_le.mp (m.q_bound _ (ht i))).1 (m.p_pos _ (ht i)).le
  · rw [div_le_iff₀ hp,mul_comm]
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (abs_le.mp (m.q_bound _ (ht i))).2 (m.p_pos _ (ht i)).le

theorem factor_pos {e u : ℝ} (he : e ∈ Icc (-m.E) m.E) (hu : m.a ≤ u) :
    0 < 1 - (m.q u - e)^2/2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp (m.q_bound u hu)
  have h1 : 0 < 1 - (m.q u-e) := by linarith [m.E_small,he.1]
  have h2 : 0 < 1 + (m.q u-e) := by linarith [m.E_small,he.2]
  linarith only [mul_pos h1 h2]

theorem Y_pos {e u : ℝ} (he : e ∈ Icc (-m.E) m.E) (hu : m.a ≤ u) :
    0 < m.toBase.Y e u :=
  mul_pos (m.p_pos u hu) (m.factor_pos he hu)


omit [Nonempty ι] in
private theorem quadratic (t f : ι → ℝ) (r e : ℝ) :
    (∑ i, f i * (1 - (m.q (t i)-r)^2/2)) =
      (∑ i, f i * (1 - (m.q (t i)-e)^2/2)) +
        (∑ i, f i * (m.q (t i)-e)) * (r-e) - (∑ i, f i) * (r-e)^2 / 2 := by
  rw [sum_mul,sum_mul,sum_div,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem square_bound (x y z : ℝ) (hz : 0 < z) :
    y*x - z*x^2/2 ≤ y^2/(2*z) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*z)]
  linarith only [sq_nonneg (y-z*x)]

theorem score_le (ht : ∀ i, m.a ≤ t i) (e : ℝ) (f : ι → ℝ) (hf : ∀ i, m.p (t i) ≤ f i) :
    m.score t ≤ (∑ i, f i * (1 - (m.q (t i) - e)^2/2)) +
      (∑ i, f i * (m.q (t i)-e))^2 / (2*(∑ i, f i)) := by
  have hp : 0 < ∑ i, f i := (m.mass_pos ht).trans_le (sum_le_sum fun i _ => hf i)
  calc
    _ ≤ ∑ i, f i * (1 - (m.q (t i) - m.avg t)^2/2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf i)
        (m.factor_pos (m.avg_mem ht) (ht i)).le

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
theorem score_le_mass (ht : ∀ i, m.a ≤ t i) : m.score t ≤ m.mass t :=
  sum_le_sum fun i _ => mul_le_of_le_one_right (m.p_pos _ (ht i)).le
    (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num)))

end Spencer.Closing.Barrier

