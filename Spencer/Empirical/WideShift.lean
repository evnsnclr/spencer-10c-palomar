module

public import Spencer.Empirical.WideInverse
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Inverse resource coordinate and tangent speed -/
open Set Filter Topology
noncomputable section
namespace Spencer.Empirical.Wide
open Global (Jet)

structure Shift (lo r : ℝ) (β β' : ℝ → ℝ) : Prop where
  range : lo < r
  start : 0.65 ≤ 18*lo
  zero : β lo = 0
  bound : ∀ v ∈ Icc lo r, β v ≤ 1
  grad : ∀ v, HasDerivAt β (β' v) v
  smooth : Differentiable ℝ β'
  slow : ∀ v ∈ Icc lo r, β' v ∈ Ico (0:ℝ) 18

def offset (n : ℕ) (β : ℝ → ℝ) (v : ℝ) := v - β v / n
def rate (n : ℕ) (β' : ℝ → ℝ) (v : ℝ) := (1 - β' v / n)⁻¹

variable {n : ℕ} {lo r a v : ℝ} {β β' : ℝ → ℝ}

theorem offset_eq (hn : 0 < n) (β : ℝ → ℝ) (v : ℝ) :
    (n:ℝ) * offset n β v = n * v - β v := by
  rw [offset,mul_sub,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

namespace Shift

variable (s : Shift lo r β β')
include s

theorem lo_pos : 0 < lo := by linarith only [s.start]

theorem start_eq (n : ℕ) : offset n β lo = lo := by simp [offset,s.zero]

theorem derivative (n : ℕ) (v : ℝ) :
    HasDerivAt (offset n β) (1-β' v/n) v :=
  (hasDerivAt_id' v).fun_sub ((s.grad v).div_const _)

theorem continuous_offset (n : ℕ) : Continuous (offset n β) :=
  continuous_iff_continuousAt.mpr fun v => (s.derivative n v).continuousAt

theorem diff_pos (hn : 18 ≤ n) (hv : v ∈ Icc lo r) : 0 < 1 - β' v / n := by
  have hn' : (18:ℝ) ≤ n := by exact_mod_cast hn
  exact sub_pos.mpr ((div_lt_one (show (0:ℝ) < n by linarith)).mpr
    ((s.slow v hv).2.trans_le hn'))

theorem rate_pos (hn : 18 ≤ n) (hv : v ∈ Icc lo r) : 0 < rate n β' v :=
  inv_pos.mpr (s.diff_pos hn hv)

theorem mono_offset (hn : 18 ≤ n) : StrictMonoOn (offset n β) (Icc lo r) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (s.continuous_offset n).continuousOn ?_
  intro u hu
  rw [(s.derivative n u).deriv]
  exact s.diff_pos hn (interior_subset hu)

theorem offset_ge (hn : 18 ≤ n) (hv : v ∈ Icc lo r) : lo ≤ offset n β v := by
  simpa only [s.start_eq] using (s.mono_offset hn).monotoneOn
    (left_mem_Icc.mpr s.range.le) hv hv.1

theorem initial (ha : lo ≤ a) (hb : a + 1/(n:ℝ) ≤ r) :
    ∃ v ∈ Icc lo r, a = offset n β v := by
  have h : β r / (n:ℝ) ≤ 1/(n:ℝ) :=
    div_le_div_of_nonneg_right (s.bound _ (right_mem_Icc.mpr s.range.le)) (by positivity)
  have hi : a ∈ Icc (offset n β lo) (offset n β r) := by
    rw [s.start_eq,offset]
    exact ⟨ha,by linarith⟩
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc s.range.le
    (s.continuous_offset n).continuousOn hi
  exact ⟨v,hv,he.symm⟩

theorem lift (hn : 18 ≤ n) (hv : v ∈ Icc lo r) {u : ℝ → ℝ} {d : ℝ}
    (hu : u 0 = offset n β v) (hj : Jet u 0 d) :
    ∃ V : ℝ → ℝ, V 0 = v ∧ (∀ᶠ t in 𝓝 0, u t = offset n β (V t)) ∧
      Jet V 0 (d * rate n β' v) := by
  have hreg : Differentiable ℝ (fun x => 1 - β' x / n) :=
    by have hh := s.smooth; fun_prop
  exact lift_jet (s.derivative n) hreg (s.diff_pos hn hv).ne' hu hj

end Shift
end Spencer.Empirical.Wide
