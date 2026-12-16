module

public import Spencer.Empirical.TrivariateInput
public import Spencer.Global.BivarPriceForm

@[expose] public section

/-! # Scaled integer polynomials for the price certificates -/
open Set
namespace Spencer.Empirical.Trivariate
open Spencer.Global Spencer.Global.Bivar
structure Scaled where
  code : Code
  den : ℕ
  pos : 0 < den

namespace Scaled

def num (p : Scaled) := p.code.poly
def input (M : Mode) (b : B) (d : ℕ) (hd : 0 < d) : Scaled := ⟨M.input b,d,hd⟩
def scalar (a : ℤ) : Scaled := input .plain [[a]] 1 (by decide)
noncomputable def val (p : Scaled) (u x z : ℝ) : ℝ := value p.num u x z / p.den

instance : Add Scaled where
  add p q :=
    let m := Nat.lcm p.den q.den
    ⟨Code.add (Code.scale (m/p.den:ℕ) p.code) (Code.scale (m/q.den:ℕ) q.code),
      m,Nat.lcm_pos p.pos q.pos⟩

instance : Neg Scaled where
  neg p := ⟨Code.scale (-1) p.code,p.den,p.pos⟩
instance : Sub Scaled where
  sub p q := p + -q
instance : Mul Scaled where
  mul p q := ⟨Code.mul p.code q.code,p.den*q.den,Nat.mul_pos p.pos q.pos⟩

@[simp] theorem val_scalar (a : ℤ) (u x z : ℝ) : (scalar a).val u x z = a := by
  change value (Mode.plain.input [[a]]).poly u x z / ((1:ℕ):ℝ) = _
  rw [Mode.value_input]
  simp [eval,ueval]
@[simp] theorem val_input (M : Mode) (p : B) (d : ℕ) (hd : 0 < d) (u x z : ℝ) :
    (input M p d hd).val u x z = eval p u (M.arg x z) / (d:ℝ) := by
  change value (M.input p).poly u x z / (d:ℝ) = _
  rw [M.value_input]

def lift (p : Form) : Scaled := input .plain p.num p.den p.pos

@[simp] theorem val_lift (p : Form) (u x z : ℝ) :
    (lift p).val u x z = p.val u x := by rw [lift,val_input]; rfl

@[simp] theorem val_neg (p : Scaled) (u x z : ℝ) : (-p).val u x z = -p.val u x z := by
  change value (times (-1) p.num) u x z / (p.den:ℝ) = _
  simp [value_times,val,neg_div]
@[simp] theorem val_mul (p q : Scaled) (u x z : ℝ) :
    (p*q).val u x z = p.val u x z * q.val u x z := by
  change value (product p.num q.num) u x z / ((p.den*q.den:ℕ):ℝ) = _
  rw [value_product,Nat.cast_mul,val,val,div_mul_div_comm]
@[simp] theorem val_add (p q : Scaled) (u x z : ℝ) :
    (p+q).val u x z = p.val u x z + q.val u x z := by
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
  change value (plus (times (m/p.den:ℕ) p.num) (times (m/q.den:ℕ) q.num)) u x z / (m:ℝ) = _
  rw [value_plus,value_times,value_times,Int.cast_natCast,Int.cast_natCast,
      ha,hb,val,val]
  field_simp
@[simp] theorem val_sub (p q : Scaled) (u x z : ℝ) :
    (p-q).val u x z = p.val u x z - q.val u x z := by
  change (p + -q).val u x z = _
  rw [val_add,val_neg,sub_eq_add_neg]

theorem val_pos {p : Scaled} {u x z : ℝ} (h : 0 < value p.num u x z) :
    0 < p.val u x z := div_pos h (by exact_mod_cast p.pos)

end Scaled
end Spencer.Empirical.Trivariate
