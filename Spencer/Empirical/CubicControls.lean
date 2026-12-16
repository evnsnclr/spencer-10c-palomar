module

public import Spencer.Empirical.CubicFast

@[expose] public section

/-! # Positive definite controls imply strict positivity at all three moments -/
namespace Spencer.Empirical.Cubic
open Spencer.Empirical.Trivariate

structure Coeff where
  a : Scaled
  b : Scaled
  c : Scaled
  d : Scaled
  f : Scaled
  g : Scaled
  k : Scaled
  h : Scaled
  l : Scaled
  m : Scaled

def Coeff.controls (r : Coeff) : Lane → Scaled :=
  lanes r.a r.b r.c r.d r.f r.g r.k r.h r.l r.m

noncomputable def Coeff.eval (r : Coeff) (u x z s t w : ℝ) : ℝ :=
  scalar s t w (r.a.val u x z) (r.b.val u x z) (r.c.val u x z) (r.d.val u x z)
    (r.f.val u x z) (r.g.val u x z) (r.k.val u x z) (r.h.val u x z)
    (r.l.val u x z) (r.m.val u x z)

theorem Coeff.positive {bits n m k : ℕ} {C : Trivariate.Box} {r : Coeff}
    (h : quick bits n m k C r.controls = true) {u x z : ℝ}
    (hc : C.Holds u x z) (f e w : ℝ) :
    0 < r.eval u x z f e w :=
  quick_pos h hc f e w

end Spencer.Empirical.Cubic
