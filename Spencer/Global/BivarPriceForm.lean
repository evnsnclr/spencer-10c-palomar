module

public import Spencer.Global.BivarDirect

@[expose] public section

/-! # Scaled integer polynomials for the price certificates -/
open Set
namespace Spencer.Global.Bivar
structure Form where
  code : Packed.Circuit
  den : ℕ
  pos : 0 < den

namespace Form

def num (p : Form) := p.code.poly
def input (b : B) (d : ℕ) (hd : 0 < d) : Form := ⟨Packed.Circuit.input b,d,hd⟩
def scalar (a : ℤ) : Form := input [[a]] 1 (by decide)
noncomputable def val (p : Form) (u z : ℝ) : ℝ := eval p.num u z / p.den

instance : Add Form where
  add p q :=
    let m := Nat.lcm p.den q.den
    ⟨Packed.Circuit.plus (Packed.Circuit.times (m/p.den:ℕ) p.code) (Packed.Circuit.times (m/q.den:ℕ) q.code),
      m,Nat.lcm_pos p.pos q.pos⟩

instance : Neg Form where
  neg p := ⟨Packed.Circuit.times (-1) p.code,p.den,p.pos⟩
instance : Sub Form where
  sub p q := p + -q
instance : Mul Form where
  mul p q := ⟨Packed.Circuit.product p.code q.code,p.den*q.den,Nat.mul_pos p.pos q.pos⟩

@[simp] theorem val_scalar (a : ℤ) (u z : ℝ) : (scalar a).val u z = a := by
  change eval [[a]] u z / ((1:ℕ):ℝ) = _
  simp [eval,ueval]
@[simp] theorem val_neg (p : Form) (u z : ℝ) : (-p).val u z = -p.val u z := by
  change eval (scale (-1) p.num) u z / (p.den:ℝ) = _
  simp [eval_scale,val,neg_div]
@[simp] theorem val_mul (p q : Form) (u z : ℝ) :
    (p*q).val u z = p.val u z * q.val u z := by
  change eval (Bivar.mul p.num q.num) u z / ((p.den*q.den:ℕ):ℝ) = _
  rw [eval_mul,Nat.cast_mul,val,val,div_mul_div_comm]
@[simp] theorem val_add (p q : Form) (u z : ℝ) :
    (p+q).val u z = p.val u z + q.val u z := by
  let m := Nat.lcm p.den q.den
  have hp : 0 < (p.den:ℝ) := by exact_mod_cast p.pos
  have hq : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.lcm_pos p.pos q.pos
  have ha : ((m / p.den : ℕ) : ℝ) = (m:ℝ)/p.den := by
    apply (eq_div_iff hp.ne').mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left p.den q.den)
  have hb : ((m / q.den : ℕ) : ℝ) = (m:ℝ)/q.den := by
    apply (eq_div_iff hq.ne').mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right p.den q.den)
  change eval (Bivar.add (scale (m/p.den:ℕ) p.num) (scale (m/q.den:ℕ) q.num)) u z / (m:ℝ) = _
  rw [eval_add,eval_scale,eval_scale,Int.cast_natCast,Int.cast_natCast,
      ha,hb,val,val]
  field_simp
@[simp] theorem val_sub (p q : Form) (u z : ℝ) :
    (p-q).val u z = p.val u z - q.val u z := by
  change (p + -q).val u z = _
  rw [val_add,val_neg,sub_eq_add_neg]

theorem val_pos {p : Form} {u z : ℝ} (h : 0 < eval p.num u z) :
    0 < p.val u z := div_pos h (by exact_mod_cast p.pos)

end Form
end Spencer.Global.Bivar
