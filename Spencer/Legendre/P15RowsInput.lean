module

public import Spencer.Legendre.P15Rows
public import Spencer.Legendre.Truncate

@[expose] public section

/-! # Evaluation of the integer forms for the four profiles -/

noncomputable section
namespace Spencer.Legendre.P15
open Spencer.Closing
open Global.Bivar Signs

def ez (e : ℝ) := (e+E)/(2*E)

def row (e t : ℝ) : Values ℝ :=
  ⟨(raw.truncate l).Y e t,(raw.truncate l).S e t,
    (raw.truncate l).ddY e t,(raw.truncate l).B e t⟩

theorem ev_val (x e : ℝ) : ev.val x (ez e) = e := by
  change eval [[-17,34]] x (ez e) / ((200:ℕ):ℝ) = _
  norm_num [eval,ueval,ez,E]
  ring

theorem half_val (x z : ℝ) : half.val x z = 1/2 := by
  change eval [[1]] x z / ((2:ℕ):ℝ) = _
  norm_num [eval,ueval]

theorem base_val (x e : ℝ) : base.val x (ez e) = 1-e^2/2 := by
  simp only [base,one,Form.val_sub,Form.val_scalar,Form.val_mul,ev_val,half_val,Int.cast_one]
  ring

theorem curve_val (p : U) (d : ℕ) (h : 0 < d) (x z : ℝ) :
    (curve p d h).val x z = ueval p x / d := by
  change eval (liftX p) x z / (d:ℝ) = _
  rw [eval_liftX]

theorem tv_val (t z : ℝ) : tv.val (pc t) z = t := by
  rw [tv,curve_val]
  norm_num [ueval,pc,a,b]
  ring

theorem p₀_val (t z : ℝ) : p₀.val (pc t) z = p t := by
  rw [p₀,curve_val,p]
  norm_num [pen,PD]

theorem p₁_val (t z : ℝ) : p₁.val (pc t) z = p' t := by
  rw [p₁,curve_val,p',ueval_scale]
  norm_num [pen,PD,b,a]
  ring

theorem p₂_val (t z : ℝ) : p₂.val (pc t) z = p'' t := by
  rw [p₂,curve_val,p'',ueval_scale]
  norm_num [pen,PD,b,a]
  ring

theorem u₀_val (t z : ℝ) : u₀.val (pc t) z = u t := by
  rw [u₀,curve_val,u]
  norm_num [uen,UD]

theorem u₁_val (t z : ℝ) : u₁.val (pc t) z = u' t := by
  rw [u₁,curve_val,u',ueval_scale]
  norm_num [uen,UD,b,a]
  ring

theorem u₂_val (t z : ℝ) : u₂.val (pc t) z = u'' t := by
  rw [u₂,curve_val,u'',ueval_scale]
  norm_num [uen,UD,b,a]
  ring

theorem h₀_val (t z : ℝ) : h₀.val (pc t) z = h t := by
  rw [h₀,curve_val,h]
  norm_num [uen,UD]

theorem h₁_val (t z : ℝ) : h₁.val (pc t) z = h' t := by
  rw [h₁,curve_val,h',ueval_scale]
  norm_num [uen,UD,b,a]
  ring

theorem h₂_val (t z : ℝ) : h₂.val (pc t) z = h'' t := by
  rw [h₂,curve_val,h'',ueval_scale]
  norm_num [uen,UD,b,a]
  ring

theorem j₀_val (t z : ℝ) : j₀.val (pc t) z = j t := by
  rw [j₀,curve_val,j]
  norm_num [uen,UD]

theorem j₁_val (t z : ℝ) : j₁.val (pc t) z = j' t := by
  rw [j₁,curve_val,j',ueval_scale]
  norm_num [uen,UD,b,a]
  ring

theorem j₂_val (t z : ℝ) : j₂.val (pc t) z = j'' t := by
  rw [j₂,curve_val,j'',ueval_scale]
  norm_num [uen,UD,b,a]
  ring

theorem drop_val (p : U) (d : ℕ) (h : 0 < d) (z : ℝ) :
    (curve (drop p) d h).val 0 z = (curve p d h).val 0 z := by
  rw [curve_val,curve_val,ueval_zero,ueval_zero]
  rfl

end Spencer.Legendre.P15
