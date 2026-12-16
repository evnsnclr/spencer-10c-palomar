module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A division-free positive definiteness test for ten scalar coefficients -/
namespace Spencer.Empirical.Cubic

def pd (a b c d f g k h l m : ℤ) : Bool :=
  let A := 2*a
  let B := 2*A*f-b*b
  let U := A*g-b*c
  let X := B*(2*A*h-c*c)-U*U
  let V := A*k-b*d
  let Y := B*(2*A*m-d*d)-V*V
  let Z := B*(A*l-c*d)-U*V
  decide (0 < A) && decide (0 < B) && decide (0 < X) && decide (Z*Z < X*Y)

noncomputable def scalar (x y z a b c d f g k h l m : ℝ) :=
  a+b*x+c*y+d*z+f*x*x+g*x*y+k*x*z+h*y*y+l*y*z+m*z*z

private lemma binary {X Y Z : ℝ} (hx : 0 < X) (hd : Z*Z < X*Y)
    {y z : ℝ} (hn : y ≠ 0 ∨ z ≠ 0) :
    0 < X*y*y+2*Z*y*z+Y*z*z := by
  by_cases hz : z = 0
  · have hy := hn.resolve_right (not_not.mpr hz)
    rw [hz]
    linarith only [mul_pos hx (sq_pos_of_ne_zero hy)]
  have he : 0 < (X*y+Z*z)^2 + (X*Y-Z*Z)*z^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hz))
  apply pos_of_mul_pos_right _ hx.le
  linarith only [he]

private lemma ternary {B U V C D W : ℝ} (hb : 0 < B)
    (hx : 0 < B*C-U*U)
    (hd : (B*W-U*V)*(B*W-U*V) < (B*C-U*U)*(B*D-V*V))
    {x y z : ℝ} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < B*x*x+2*U*x*y+2*V*x*z+C*y*y+2*W*y*z+D*z*z := by
  by_cases hyz : y ≠ 0 ∨ z ≠ 0
  · have he := binary hx hd hyz
    apply pos_of_mul_pos_right _ hb.le
    linarith only [he,sq_nonneg (B*x+U*y+V*z)]
  · have hx' := hn.resolve_right hyz
    push Not at hyz
    rw [hyz.1,hyz.2]
    linarith only [mul_pos hb (sq_pos_of_ne_zero hx')]

private lemma sufficient {a b c d f g k h l m : ℝ} (ha : 0 < 2*a)
    (hb : 0 < 2*(2*a)*f-b*b)
    (hx : 0 < (2*(2*a)*f-b*b)*(2*(2*a)*h-c*c)-(2*a*g-b*c)*(2*a*g-b*c))
    (hd : let B := 2*(2*a)*f-b*b
          let U := 2*a*g-b*c
          let V := 2*a*k-b*d
          let Z := B*(2*a*l-c*d)-U*V
          Z*Z < (B*(2*(2*a)*h-c*c)-U*U)*(B*(2*(2*a)*m-d*d)-V*V))
    (x y z : ℝ) : 0 < scalar x y z a b c d f g k h l m := by
  by_cases hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
  · have he := ternary hb hx (V:=2*a*k-b*d) (W:=2*a*l-c*d) (D:=2*(2*a)*m-d*d) hd hn
    unfold scalar
    apply pos_of_mul_pos_right _ (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ha.le)
    linarith only [he,sq_nonneg (2*a+b*x+c*y+d*z)]
  · push Not at hn
    simp only [scalar,hn.1,hn.2.1,hn.2.2,mul_zero,add_zero]
    linarith only [ha]

theorem pd_pos {a b c d f g k h l m : ℤ} (hp : pd a b c d f g k h l m = true)
    (x y z : ℝ) : 0 < scalar x y z a b c d f g k h l m := by
  simp only [pd,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨ha,hb⟩,hx⟩,hd⟩ := hp
  apply sufficient
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hx
  · dsimp only
    exact_mod_cast hd

end Spencer.Empirical.Cubic
