module

public import Spencer.Global.TiltData
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Endpoint tests for an interval of tilts -/
open Set
noncomputable section
namespace Spencer.Global.Tilt.Rule

variable (P : Rule)

def PanelBound (T t : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1,
    P.tFactor T t x 1 ≤ Real.exp (-(T*t/P.alphaLo)*P.budget x/P.R) ∧
    P.tFactor T t x (-1) ≤ Real.exp (-(T*t/P.alphaLo)*P.budget x/P.R)

private def charge (T t x : ℝ) : ℝ := T*t/P.alphaLo*P.budget x/P.R

private theorem normalized (T t x u : ℝ) :
    u ≤ Real.exp (-(T*t/P.alphaLo)*P.budget x/P.R) ↔
    u * Real.exp (P.charge T t x) ≤ 1 := by
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (P.charge T t x)), ← Real.exp_add]
  rw [show -(T*t/P.alphaLo)*P.budget x/P.R + P.charge T t x = 0 by unfold charge; ring,
    Real.exp_zero]

private theorem term_mid {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {w : ℝ} (hw : 0 ≤ w) (T x l h y : ℝ) :
    w * P.tDecay T (a*l+b*h) y * Real.exp (P.charge T (a*l+b*h) x) ≤
      a*(w * P.tDecay T l y * Real.exp (P.charge T l x)) +
      b*(w * P.tDecay T h y * Real.exp (P.charge T h x)) := by
  let g (t : ℝ) := -(P.kappa t-T)*y - P.lam*y^2 + P.charge T t x
  have he : g (a*l+b*h) = a*g l+b*g h := by
    unfold g charge kappa
    linear_combination (P.lam*y^2 - P.alphaLo*P.B*y - T*y) * hab
  have hc := convexOn_exp.2 (mem_univ (g l)) (mem_univ (g h)) ha hb hab
  simp only [smul_eq_mul, ← he] at hc
  simp only [tDecay, mul_assoc, ← Real.exp_add]
  dsimp [g] at hc
  linarith only [mul_le_mul_of_nonneg_left hc hw]

private theorem from_ends {T l h t x : ℝ} (hwt : ∀ b, 0 ≤ P.wt x b)
    (b : ℝ) (hl : P.tFactor T l x b ≤ Real.exp (-(T*l/P.alphaLo)*P.budget x/P.R))
    (hh : P.tFactor T h x b ≤ Real.exp (-(T*h/P.alphaLo)*P.budget x/P.R))
    (ht : t ∈ Icc l h) :
    P.tFactor T t x b ≤ Real.exp (-(T*t/P.alphaLo)*P.budget x/P.R) := by
  rcases (ht.1.trans ht.2).eq_or_lt with e | e
  · rw [show t = l by linarith [ht.1, ht.2]]
    exact hl
  have hpos : 0 < h-l := sub_pos.mpr e
  let a := (h-t)/(h-l)
  let c := (t-l)/(h-l)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) hpos.le
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
  have hac : a+c=1 := by unfold a c; field_simp; ring
  have et : a*l+c*h=t := by unfold a c; field_simp; ring
  have up := P.term_mid ha hc hac
    (mul_nonneg (hwt true) (Real.exp_pos (-T*(1-x))).le) T x l h ((1-b)*(1-x))
  have dn := P.term_mid ha hc hac
    (mul_nonneg (hwt false) (Real.exp_pos (-T*(1+x))).le) T x l h ((1+b)*(1+x))
  rw [et] at up dn
  rw [P.normalized] at hl hh ⊢
  unfold tFactor at hl hh ⊢
  linarith only [up, dn, mul_le_mul_of_nonneg_left hl ha,
    mul_le_mul_of_nonneg_left hh hc, hac]

theorem panel_mid {T l h t : ℝ} (hwt : ∀ x ∈ Icc (0:ℝ) 1, ∀ b, 0 ≤ P.wt x b)
    (hl : P.PanelBound T l) (hh : P.PanelBound T h) (ht : t ∈ Icc l h) :
    P.PanelBound T t := by
  intro x hx
  exact ⟨P.from_ends (hwt x hx) 1 (hl x hx).1 (hh x hx).1 ht,
    P.from_ends (hwt x hx) (-1) (hl x hx).2 (hh x hx).2 ht⟩

theorem panel_tail {l t : ℝ} (hwt : ∀ x ∈ Icc (0:ℝ) 1, ∀ b, 0 ≤ P.wt x b)
    (ha : 0 < P.alphaLo) (hA : 0 < P.A) (hl : P.PanelBound 0 l) (ht : l ≤ t) :
    P.PanelBound 0 t := by
  intro x hx
  have hk : P.kappa l ≤ P.kappa t := by
    unfold kappa
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left ht (by positivity)) _) ha.le
  have hd (y : ℝ) (hy : 0 ≤ y) : P.tDecay 0 t y ≤ P.tDecay 0 l y := by
    unfold tDecay
    rw [Real.exp_le_exp]
    exact sub_le_sub_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (sub_le_sub_right hk _)) hy) _
  have hm (b : ℝ) (hb : |b| ≤ 1) : P.tFactor 0 t x b ≤ P.tFactor 0 l x b := by
    unfold tFactor
    refine add_le_add
      (mul_le_mul_of_nonneg_left (hd _ ?_) (mul_nonneg (hwt x hx true) (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_left (hd _ ?_) (mul_nonneg (hwt x hx false) (Real.exp_pos _).le))
    · exact mul_nonneg (sub_nonneg.mpr (abs_le.mp hb).2) (sub_nonneg.mpr hx.2)
    · exact mul_nonneg (by linarith [(abs_le.mp hb).1]) (by linarith [hx.1])
  have h := hl x hx
  simp only [zero_mul, zero_div, neg_zero, Real.exp_zero] at h ⊢
  exact ⟨(hm 1 (by norm_num)).trans h.1, (hm (-1) (by norm_num)).trans h.2⟩

end Spencer.Global.Tilt.Rule
