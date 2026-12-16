module

public import Spencer.Legendre.P15RowsInput

@[expose] public section

/-! # Identification of the moving, fixed and tail rows of the price test -/

noncomputable section
namespace Spencer.Legendre.P15
open Spencer.Closing hiding Base Barrier center d
open Global.Bivar Signs

theorem left_J (t e : ℝ) (ht : t ≤ l) :
    left.J.val (pc t) (ez e) = (raw.truncate l).J t := by
  simp only [Inputs.J,left,Form.val_add,p₀_val,j₀_val,Legendre.Base.J,Legendre.Base.truncate,cutoff,if_pos ht,raw]

theorem left_dY (t e : ℝ) (ht : t ≤ l) :
    left.Y'.val (pc t) (ez e) = (raw.truncate l).dY e t := by
  simp only [Inputs.Y',left,Form.val_sub,Form.val_add,Form.val_mul,half_val,ev_val,
    p₁_val,u₁_val,h₁_val,j₁_val,Legendre.Base.dY,Legendre.Base.truncate,cutoff,if_pos ht,raw]
  ring

theorem left_dB (t e : ℝ) (ht : t ≤ l) :
    left.B'.val (pc t) (ez e) = (raw.truncate l).dB e t := by
  simp only [Inputs.B',left,Form.val_add,Form.val_sub,Form.val_mul,ev_val,
    p₁_val,h₁_val,j₁_val,Legendre.Base.dB,Legendre.Base.truncate,cutoff,if_pos ht,raw]

theorem left_val (t e : ℝ) (ht : t ≤ l) : left.vals.val (pc t) (ez e) = row e t := by
  simp only [Values.val,Inputs.vals,Inputs.Y,Inputs.Y',Inputs.Y'',Inputs.J,
    Inputs.B,left,two,Form.val_sub,Form.val_mul,Form.val_add,Form.val_neg,
    Form.val_scalar,half_val,ev_val,p₀_val,p₁_val,p₂_val,
    u₀_val,u₁_val,u₂_val,
    h₀_val,h₁_val,h₂_val,
    j₀_val,j₁_val,j₂_val,tv_val,
    Int.cast_ofNat,row,Legendre.Base.S,Legendre.Base.ddY,Legendre.Base.dY,Legendre.Base.Y,Legendre.Base.B,Legendre.Base.YF,Legendre.Base.BF,Legendre.Base.truncate,
    cutoff,if_pos ht,raw]
  congr 1 <;> ring

theorem right_val (t e : ℝ) (ht : l < t) : right.val (pc t) (ez e) = row e t := by
  simp only [Values.val,right,two,Form.val_sub,Form.val_mul,Form.val_neg,Form.val_scalar,
    base_val,ev_val,p₀_val,p₁_val,p₂_val,tv_val,Int.cast_ofNat,row,Legendre.Base.S,Legendre.Base.ddY,Legendre.Base.dY,
    Legendre.Base.Y,Legendre.Base.B,Legendre.Base.YF,Legendre.Base.BF,Legendre.Base.truncate,cutoff,if_neg (not_le.mpr ht),raw]
  congr 1 <;> ring

private theorem fixed_tv (z : ℝ) : (curve [253] 200 (by decide)).val 0 z = tv.val 0 z := by
  rw [curve_val,tv,curve_val,ueval_zero,ueval_zero]
  rfl

theorem fixed_val (e : ℝ) :
    fixed.vals.val 0 (ez e) = {row e a with W := (fixed.vals.val 0 (ez e)).W} := by
  rw [← left_val a e (by norm_num [a,l]),show pc a = 0 by simp [pc]]
  simp only [Values.val,Inputs.vals,Inputs.Y,Inputs.Y',Inputs.J,Inputs.B,fixed,
    left,p₀,p₁,u₀,u₁,h₀,h₁,j₀,j₁,Form.val_add,Form.val_sub,Form.val_mul,Form.val_neg,fixed_tv,drop_val]

private theorem kb_val (z : ℝ) : kb.val 0 z = k*b-2 := by
  change eval [[432544*55-2000000]] 0 z / ((1000000:ℕ):ℝ) = _
  norm_num [eval,ueval,b,k]

private theorem kk_val (z : ℝ) : kk.val 0 z = k^2 := by
  change eval [[432544^2]] 0 z / ((10000000000:ℕ):ℝ) = _
  norm_num [eval,ueval,k]

theorem tail_val (e : ℝ) :
    tail.val 0 (ez e) = ⟨1-e^2/2,(k*b-2)*(1-e^2/2),k^2*(1-e^2/2),-e⟩ := by
  simp only [tail,Values.val,Form.val_mul,Form.val_neg,base_val,ev_val,kb_val,kk_val]

end Spencer.Legendre.P15
