module

public import Spencer.Empirical.Params
public import Spencer.Global.MarginJet

@[expose] public section

/-!
# Second derivatives along resource-tangent paths

The first derivative of a normalized row controls the extra linear
tangency. Its second derivative contributes both drift and curvature.
-/

noncomputable section
namespace Spencer.Empirical
open Global (Jet MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {U v y : ℝ → ℝ} {a b d : ℝ}
  {L Lp : ℝ → ℝ} {f fv fz fzz : ℝ → ℝ → ℝ}

theorem level_jet (n : ℕ) (hU : Jet U 0 (-2*d)) (hpos : 0 < U 0) :
    Jet (fun t => level n (U t)) 0 (-2 * (speed n (U 0) * d)) := by
  have hj := (hU.div_const (3/40)).congr (zero_div _) rfl
  have hs := Global.MarginData.sqrt_jet hj rfl (div_pos hpos (by norm_num))
  refine (hU.add ((hs.sub (Jet.const 1)).div_const n)).congr (by simp) ?_
  unfold speed scale
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem frac_jet (s : MovingSmooth L Lp f fv fz fzz)
    (hu : Jet v 0 b) (hL : 0 < L (v 0)) (hy : Jet y a 0) :
    Jet (fun t => frac L (v t) (y t)) (2*y 0*a / L (v 0))
      (2*a^2 / L (v 0) - frac L (v 0) (y 0) * Lp (v 0) * b / L (v 0)) := by
  have hj := hu.comp_zero (Filter.Eventually.of_forall s.L_deriv) (s.Lp_diff _)
  have hh := (hy.mul hy).mul (hj.inv hL.ne')
  simp only [frac, sq, div_eq_mul_inv] at *
  refine hh.congr ?_ ?_
  · ring
  · simp only [mul_inv]
    ring

def rowSecond (L Lp : ℝ → ℝ) (fv fz fzz : ℝ → ℝ → ℝ) (v z a b : ℝ) : ℝ :=
  ((L v*fv v z - Lp v*z*fz v z)*b + 2*(fz v z + 2*z*fzz v z)*a^2)/L v

theorem surface_jet (s : MovingSmooth L Lp f fv fz fzz)
    (hu : Jet v 0 b) (hL : 0 < L (v 0)) (hy : Jet y a 0) :
    Jet (fun t => f (v t) (frac L (v t) (y t)))
      (2 / L (v 0) * ((fz (v 0) (frac L (v 0) (y 0)) * y 0) * a))
      (rowSecond L Lp fv fz fzz (v 0) (frac L (v 0) (y 0)) a b) := by
  refine (s.h_jet v _ _ _ _ hu (frac_jet s hu hL hy)).congr (by ring) ?_
  unfold rowSecond frac
  field_simp
  ring

variable {Y : ℝ → Fin n → ℝ} {A : Fin n → ℝ}

def rowSum (L Lp : ℝ → ℝ) (fv fz fzz : ℝ → ℝ → ℝ) (v : ℝ)
    (Y A : Fin n → ℝ) (b : ℝ) : ℝ :=
  ∑ i, rowSecond L Lp fv fz fzz v (frac L v (Y i)) (A i) b

theorem surface_sum_jet (s : MovingSmooth L Lp f fv fz fzz)
    (hu : Jet v 0 b) (hL : 0 < L (v 0)) (hy : ∀ i, Jet (fun t => Y t i) (A i) 0) :
    Jet (fun t => ∑ i, f (v t) (frac L (v t) (Y t i)))
      (2 / L (v 0) * ∑ i, (fz (v 0) (frac L (v 0) (Y 0 i)) * Y 0 i) * A i)
      (rowSum L Lp fv fz fzz (v 0) (Y 0) A b) := by
  rw [Finset.mul_sum]
  exact Jet.sum fun i => surface_jet s hu hL (hy i)

theorem moment_jet (s : MovingSmooth L Lp f fv fz fzz)
    (hu : Jet v 0 b) (hL : 0 < L (v 0)) (hy : ∀ i, Jet (fun t => Y t i) (A i) 0)
    (htan : (∑ i, (fz (v 0) (frac L (v 0) (Y 0 i)) * Y 0 i) * A i) = 0) :
    Jet (fun t => moment L f (v t) (Y t)) 0
      (rowSum L Lp fv fz fzz (v 0) (Y 0) A b / n) := by
  exact ((surface_sum_jet s hu hL hy).div_const n).congr (by rw [htan,mul_zero,zero_div]) rfl

theorem extra_jet {e : ℝ → ℝ} {k : ℝ} (lo r : ℝ) (hu : Jet v 0 b) (he : Jet e 0 k) :
    Jet (fun t => extra lo r (v t) (e t)) 0
      (progress lo r (v 0) * e 0 * k + b * (e 0)^2 / (2*(r-lo))) := by
  simp only [extra,progress,sq]
  refine (((((hu.sub (Jet.const lo)).div_const (r-lo))).mul (he.mul he)).div_const 2).congr
    (by simp) ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Spencer.Empirical
