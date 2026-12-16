module

public import Spencer.Empirical.CubicPanel
public import Spencer.Empirical.TrivariateScaled

@[expose] public section

/-! # Removing zero leading terms and common factors before packing -/
namespace Spencer.Empirical.Cubic.Price
open Set Spencer.Global.Bivar Spencer.Empirical.Trivariate

def trimU : U → U
  | [] => []
  | c::p =>
    let q := trimU p
    if c = 0 ∧ q = [] then [] else c::q

theorem ueval_trimU (p : U) (z : ℝ) : ueval (trimU p) z = ueval p z := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [trimU,ueval,← ih]
    split
    next h => simp [h.1,h.2,ueval]
    next _ => rfl

def trimB : B → B
  | [] => []
  | c::p =>
    let q := trimB p
    let d := trimU c
    if d = [] ∧ q = [] then [] else d::q

theorem eval_trimB (p : B) (u z : ℝ) : eval (trimB p) u z = eval p u z := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [trimB,eval,← ih]
    split
    next h =>
      have ht := ueval_trimU c z
      rw [h.1] at ht
      simp [h.2,← ht,ueval,eval]
    next _ => rw [eval,ueval_trimU]

def factor (a b d : ℤ) : ℤ :=
  let g := Int.gcd (Int.gcd a b) d
  if g = 0 then 1 else g

theorem factor_props (a b d : ℤ) :
    factor a b d ≠ 0 ∧ factor a b d ∣ a ∧ factor a b d ∣ b ∧ factor a b d ∣ d := by
  simp only [factor]
  split
  next _ => simp
  next hg =>
    have h := Int.gcd_dvd_left (Int.gcd a b) d
    exact ⟨by exact_mod_cast hg,dvd_trans h (Int.gcd_dvd_left a b),
      dvd_trans h (Int.gcd_dvd_right a b),Int.gcd_dvd_right _ _⟩

private theorem reduced (a d g : ℤ) (hg : g ≠ 0) (ha : g ∣ a) (hd : g ∣ d) :
    (↑(a/g):ℝ) / ↑(d/g) = (a:ℝ)/d := by
  have h : (g:ℝ) ≠ 0 := by exact_mod_cast hg
  rw [← mul_div_mul_right _ _ h,← Int.cast_mul,← Int.cast_mul,Int.ediv_mul_cancel ha,
    Int.ediv_mul_cancel hd]

theorem reduced_a (a b d : ℤ) :
    (↑(a/factor a b d):ℝ) / ↑(d/factor a b d) = (a:ℝ)/d := by
  have h := factor_props a b d
  exact reduced a d _ h.1 h.2.1 h.2.2.2

theorem reduced_b (a b d : ℤ) :
    (↑(b/factor a b d):ℝ) / ↑(d/factor a b d) = (b:ℝ)/d := by
  have h := factor_props a b d
  exact reduced b d _ h.1 h.2.2.1 h.2.2.2

end Spencer.Empirical.Cubic.Price
