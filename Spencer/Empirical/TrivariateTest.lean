module

public import Spencer.Empirical.TrivariateScaled

@[expose] public section

/-! # One uniform quadratic certificate over a three-coordinate box -/
namespace Spencer.Empirical.Trivariate
open Set

structure Triple where
  a : Scaled
  b : Scaled
  c : Scaled

namespace Triple

def controls (p q r : Scaled) : Triple :=
  ⟨Scaled.scalar 25*p - Scaled.scalar 5*q + r,
   Scaled.scalar 50*p + Scaled.scalar 15*q - Scaled.scalar 8*r,
   Scaled.scalar 25*p + Scaled.scalar 20*q + Scaled.scalar 16*r⟩

def test (bits n m k : ℕ) (C : Box) (T : Triple) : Bool :=
  decide (T.a.den = T.b.den ∧ T.a.den = T.c.den) &&
    Code.test bits n m k C T.a.code T.b.code T.c.code

theorem test_pos {bits n m k : ℕ} {C : Box} {T : Triple} {u x z w : ℝ}
    (h : test bits n m k C T = true)
    (hx : C.Holds u x z) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < mix w (T.a.val u x z) (T.b.val u x z) (T.c.val u x z) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := Code.test_pos h.2 hx hw
  have hd : 0 < (T.a.den:ℝ) := by exact_mod_cast T.a.pos
  unfold Scaled.val Scaled.num
  rw [← h.1.1,← h.1.2]
  have eq (a b c d : ℝ) : mix w (a/d) (b/d) (c/d) = mix w a b c / d := by
    unfold mix; ring
  rw [eq]
  exact div_pos ht hd

theorem quad_pos {bits n m k : ℕ} {C : Box} {p q r : Scaled} {u x z e : ℝ}
    (h : test bits n m k C (controls p q r) = true)
    (hx : C.Holds u x z) (he : e ∈ Icc (-0.2:ℝ) 0.8) :
    0 < p.val u x z + e*q.val u x z + e^2*r.val u x z := by
  have hw : e+1/5 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := he
    constructor <;> linarith
  have h₁ := test_pos h hx hw
  simp only [controls,mix,Scaled.val_add,Scaled.val_mul,Scaled.val_sub,Scaled.val_scalar] at h₁
  push_cast at h₁
  linarith only [h₁]

end Triple
end Spencer.Empirical.Trivariate
