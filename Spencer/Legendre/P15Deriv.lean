module

public import Spencer.Global.BivarOps
public import Spencer.Legendre.P15Data
public import Spencer.Global.BivarCalculus
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Derivatives of the four polynomial profiles and values at their joins -/

noncomputable section
namespace Spencer.Legendre.P15
open Global.Bivar

theorem dpc (t : ℝ) : HasDerivAt pc (1 / (b - a)) t :=
  ((hasDerivAt_id' t).sub_const a).div_const (b - a)

theorem dp (t : ℝ) : HasDerivAt p (p' t) t := by
  unfold p p'
  convert ((hasDerivAt_ueval pnum (pc t)).comp t (dpc t)).div_const PD using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem ddp (t : ℝ) : HasDerivAt p' (p'' t) t := by
  unfold p' p''
  convert ((hasDerivAt_ueval (ud pnum) (pc t)).comp t (dpc t)).div_const
    (PD * (b - a)) using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring

theorem du (t : ℝ) : HasDerivAt u (u' t) t := by
  unfold u u'
  convert ((hasDerivAt_ueval unum (pc t)).comp t (dpc t)).div_const UD using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem ddu (t : ℝ) : HasDerivAt u' (u'' t) t := by
  unfold u' u''
  convert ((hasDerivAt_ueval (ud unum) (pc t)).comp t (dpc t)).div_const
    (UD * (b - a)) using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring

theorem dh (t : ℝ) : HasDerivAt h (h' t) t := by
  unfold h h'
  convert ((hasDerivAt_ueval hnum (pc t)).comp t (dpc t)).div_const UD using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem ddh (t : ℝ) : HasDerivAt h' (h'' t) t := by
  unfold h' h''
  convert ((hasDerivAt_ueval (ud hnum) (pc t)).comp t (dpc t)).div_const
    (UD * (b - a)) using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring

theorem dj (t : ℝ) : HasDerivAt j (j' t) t := by
  unfold j j'
  convert ((hasDerivAt_ueval jnum (pc t)).comp t (dpc t)).div_const UD using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem ddj (t : ℝ) : HasDerivAt j' (j'' t) t := by
  unfold j' j''
  convert ((hasDerivAt_ueval (ud jnum) (pc t)).comp t (dpc t)).div_const
    (UD * (b - a)) using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring

def rval (a d : ℤ) : U → ℤ
  | [] => 0
  | c :: q => c * d^(q.length+1) + a * rval a d q

theorem rval_eq (a d : ℤ) (hd : 0 < (d : ℝ)) (q : U) :
    (rval a d q : ℝ) = (d:ℝ)^q.length * ueval q (a/d) := by
  induction q with
  | nil => simp [rval,ueval]
  | cons c q ih =>
    rw [rval,List.length_cons,ueval,Int.cast_add,Int.cast_mul,Int.cast_mul,ih,Int.cast_pow,pow_succ]
    field_simp

private theorem zero_at_l (w : U) (hw : rval 1115 4235 w = 0) :
    ueval w (pc l) = 0 := by
  have h : pc l = ((1115:ℤ):ℝ)/((4235:ℤ):ℝ) := by norm_num [pc,l,a,b]
  rw [h]
  have hz := rval_eq 1115 4235 (by norm_num) w
  rw [hw,Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by positivity)

theorem u_zero : u l = 0 := by
  rw [u,zero_at_l _ (by decide +kernel),zero_div]

theorem du_zero : u' l = 0 := by
  rw [u',zero_at_l _ (by decide +kernel),zero_div]

theorem ddu_zero : u'' l = 0 := by
  rw [u'',zero_at_l _ (by decide +kernel),zero_div]

theorem h_zero : h l = 0 := by
  rw [h,zero_at_l _ (by decide +kernel),zero_div]

theorem dh_zero : h' l = 0 := by
  rw [h',zero_at_l _ (by decide +kernel),zero_div]

theorem ddh_zero : h'' l = 0 := by
  rw [h'',zero_at_l _ (by decide +kernel),zero_div]

theorem j_zero : j l = 0 := by
  rw [j,zero_at_l _ (by decide +kernel),zero_div]

theorem dj_zero : j' l = 0 := by
  rw [j',zero_at_l _ (by decide +kernel),zero_div]

theorem ddj_zero : j'' l = 0 := by
  rw [j'',zero_at_l _ (by decide +kernel),zero_div]

theorem join : -k*p b < p' b := by
  have hn : pnum.sum = 54038388350 := by decide +kernel
  have hd : (ud pnum).sum = -989812414320 := by decide +kernel
  have h : pc b = 1 := by norm_num [pc,a,b]
  rw [p,p',h,ueval_one,ueval_one,hn,hd]
  norm_num [a,b,k,PD]

end Spencer.Legendre.P15
