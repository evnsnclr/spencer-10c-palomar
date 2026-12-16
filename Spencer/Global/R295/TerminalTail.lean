module

public import Spencer.Global.R295.RankMarginData
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential continuation with a downward derivative jump

The polynomial is continued past `b` by a decaying elementary function.
At the join the derivative jumps down. We select the smooth polynomial
majorant there, without assuming differentiability of the piecewise
function at the join.
-/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.R295.RankMargin

variable (m : RankMargin)

def tail (t : ℝ) := m.p m.b * Real.exp (-m.k * (t-m.b))
def tail' (t : ℝ) := -m.k * m.tail t
def tail'' (t : ℝ) := m.k^2 * m.tail t
def phi (t : ℝ) := if t ≤ m.b then m.p t else m.tail t
def dphi (t : ℝ) := if t ≤ m.b then m.p' t else m.tail' t
def ddphi (t : ℝ) := if t ≤ m.b then m.p'' t else m.tail'' t
def psi (t : ℝ) := -t * m.dphi t - 2 * m.phi t

theorem a_b : m.a < m.b := m.a_mid.trans m.mid_b
theorem pb_pos : 0 < m.p m.b :=
  (Real.exp_pos _).trans_le (m.majorizes m.b ⟨m.mid_b.le, le_rfl⟩)

theorem tail_at : m.tail m.b = m.p m.b := by
  simp [tail]

theorem tail'_at : m.tail' m.b = -m.k * m.p m.b := by rw [tail',m.tail_at]

theorem d_tail (t : ℝ) : HasDerivAt m.tail (m.tail' t) t := by
  have h : HasDerivAt (fun u : ℝ => -m.k * (u-m.b)) (-m.k) t := by
    simpa using (((hasDerivAt_id' t).sub_const m.b).const_mul (-m.k))
  unfold tail' tail
  convert h.exp.const_mul (m.p m.b) using 1
  all_goals first | rfl | ring

theorem dd_tail (t : ℝ) : HasDerivAt m.tail' (m.tail'' t) t := by
  unfold tail' tail''
  convert (m.d_tail t).const_mul (-m.k) using 1
  all_goals first | rfl | unfold tail'; ring

theorem tail_pos (t : ℝ) : 0 < m.tail t :=
  mul_pos m.pb_pos (Real.exp_pos _)

theorem tail'_neg (t : ℝ) : m.tail' t < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos m.k_pos) (m.tail_pos t)

theorem tail''_pos (t : ℝ) : 0 < m.tail'' t :=
  mul_pos (pow_pos m.k_pos _) (m.tail_pos t)

theorem tail_psi (t : ℝ) : -t * m.tail' t - 2 * m.tail t =
    (m.k * t - 2) * m.tail t := by unfold tail'; ring

theorem continuous_p : Continuous m.p :=
  continuous_iff_continuousAt.mpr fun t => (m.dp t).continuousAt

theorem continuous_tail : Continuous m.tail :=
  continuous_iff_continuousAt.mpr fun t => (m.d_tail t).continuousAt

theorem continuous_phi : Continuous m.phi :=
  Continuous.if_le m.continuous_p m.continuous_tail continuous_id continuous_const
    (fun t (h : t = m.b) => h ▸ m.tail_at.symm)

theorem anti_p : AntitoneOn m.p (Icc m.a m.b) := by
  refine (strictAntiOn_of_deriv_neg (convex_Icc m.a m.b) m.continuous_p.continuousOn ?_).antitoneOn
  intro t ht
  rw [(m.dp t).deriv]
  exact m.decreasing t (interior_subset ht)

theorem anti_tail : AntitoneOn m.tail (Ici m.b) := by
  refine (strictAntiOn_of_deriv_neg (convex_Ici m.b) m.continuous_tail.continuousOn ?_).antitoneOn
  intro t ht
  rw [(m.d_tail t).deriv]
  exact m.tail'_neg t

end Spencer.Global.R295.RankMargin
