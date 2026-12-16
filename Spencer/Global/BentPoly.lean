module

public import Spencer.Global.BivarBernstein
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Positive-denominator polynomials for the one-coordinate checks. -/
namespace Spencer.Global.Bent
open Bivar

structure Poly where
  num : U
  den : ℤ
  pos : 0 < den

namespace Poly

instance (n : ℕ) : OfNat Poly n := ⟨⟨[n],1,by decide⟩⟩
instance : Add Poly := ⟨fun p q =>
  ⟨uadd (uscale q.den p.num) (uscale p.den q.num),p.den*q.den,mul_pos p.pos q.pos⟩⟩
instance : Sub Poly := ⟨fun p q =>
  ⟨usub (uscale q.den p.num) (uscale p.den q.num),p.den*q.den,mul_pos p.pos q.pos⟩⟩
instance : Mul Poly := ⟨fun p q =>
  ⟨umul p.num q.num,p.den*q.den,mul_pos p.pos q.pos⟩⟩

def power (p : Poly) : ℕ → Poly
  | 0 => 1
  | n+1 => power p n * p
instance : Pow Poly ℕ := ⟨power⟩

noncomputable def atR (p : Poly) (x : ℝ) := ueval p.num x / p.den
def check (p : Poly) := ucheck 0 1 1 p.num

theorem den_pos (p : Poly) : 0 < (p.den : ℝ) := by exact_mod_cast p.pos

theorem sound (p : Poly) (hc : p.check = true) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < p.atR x := div_pos (ucheck_unit _ hc x hx hx') p.den_pos

theorem ev_nat (n : ℕ) (x : ℝ) : (ofNat(n) : Poly).atR x = (n : ℝ) := by
  change ueval [↑n] x / ((1:ℤ):ℝ) = _
  simp [ueval]

theorem ev_add (p q : Poly) (x : ℝ) : (p+q).atR x = p.atR x + q.atR x := by
  change ueval (uadd (uscale q.den p.num) (uscale p.den q.num)) x /
    ↑(p.den*q.den) = _
  have hp := p.den_pos
  have hq := q.den_pos
  rw [ueval_add,ueval_scale,ueval_scale,Int.cast_mul,atR,atR]
  field_simp

theorem ev_sub (p q : Poly) (x : ℝ) : (p-q).atR x = p.atR x - q.atR x := by
  change ueval (usub (uscale q.den p.num) (uscale p.den q.num)) x /
    ↑(p.den*q.den) = _
  have hp := p.den_pos
  have hq := q.den_pos
  rw [ueval_sub,ueval_scale,ueval_scale,Int.cast_mul,atR,atR]
  field_simp

theorem ev_mul (p q : Poly) (x : ℝ) : (p*q).atR x = p.atR x * q.atR x := by
  change ueval (umul p.num q.num) x / ↑(p.den*q.den) = _
  rw [ueval_mul, Int.cast_mul, atR,atR,div_mul_div_comm]

theorem ev_pow (p : Poly) (n : ℕ) (x : ℝ) : (p^n).atR x = (p.atR x)^n := by
  change (power p n).atR x = _
  induction n with
  | zero => rw [power, ev_nat,pow_zero]; simp
  | succ n ih => rw [power,ev_mul,ih,pow_succ]

end Poly
end Spencer.Global.Bent
