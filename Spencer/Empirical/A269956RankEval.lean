module

public import Spencer.Empirical.A269956RankScan
public import Spencer.Empirical.WideStrip
public import Spencer.Global.BivarFast

@[expose] public section

/-! # Reading the scaled rank residuals as inequalities over the reals -/

open Set
namespace Spencer.Empirical.A269956.Check
open Spencer.Global.Bivar Spencer.Global.Bivar.Price

noncomputable section

theorem coord_progress (v : ℝ) : coord v = progress lo (59/200) v := by
  norm_num [coord,progress,lo,Δ]

@[simp] theorem val_pV (v : ℝ) : pV.atU (coord v) = v := by
  norm_num [pV,Curve.atU,coord,lo,Δ,ueval]
  ring

@[simp] theorem val_pU (v : ℝ) : pU.atU (coord v) = progress lo (59/200) v := by
  rw [coord_progress]
  simp [pU,Curve.atU,ueval]

@[simp] theorem val_pZ (u z : ℝ) : pZ.val u z = z := by
  change eval [[0,1]] u z / ((1:ℕ):ℝ) = z
  simp [eval,ueval]

@[simp] theorem val_pR (u z : ℝ) : pR.val u z = 1/(59/200) := by
  change eval [[200]] u z / ((59:ℕ):ℝ) = _
  norm_num [eval,ueval]

@[simp] theorem val_small (x : ℤ) (u z : ℝ) : (small x).val u z = unit x := by
  change eval [[x]] u z / ((1000000:ℕ):ℝ) = _
  norm_num [eval,ueval,unit]

@[simp] theorem val_pS (v z : ℝ) : pS.val (coord v) z = σ v := by
  change eval (zzero σnum) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  rw [eval_zzero]
  norm_num [σ,D]

@[simp] theorem val_pSp (v z : ℝ) : pSp.val (coord v) z = σp v := by
  change eval (zzero (dx σnum)) (coord v) z / ((24040685030000:ℕ):ℝ) = _
  rw [eval_zzero]
  norm_num [σp,D,Δ]

@[simp] theorem val_pH (v z : ℝ) : pH.val (coord v) z = h v z := by
  change eval hnum (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [h,D]

@[simp] theorem val_pHz (v z : ℝ) : pHz.val (coord v) z = hz v z := by
  change eval (dz hnum) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [hz,D]

@[simp] theorem val_pHzz (v z : ℝ) : pHzz.val (coord v) z = hzz v z := by
  change eval (dz (dz hnum)) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [hzz,D]

@[simp] theorem val_pG (v z : ℝ) : pG.val (coord v) z = g v z := by
  change eval gnum (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [g,D]

@[simp] theorem val_pGz (v z : ℝ) : pGz.val (coord v) z = gz v z := by
  change eval (dz gnum) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [gz,D]

@[simp] theorem val_pGzz (v z : ℝ) : pGzz.val (coord v) z = gzz v z := by
  change eval (dz (dz gnum)) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [gzz,D]

@[simp] theorem val_pJ (v z : ℝ) : pJ.val (coord v) z = j v z := by
  change eval jnum (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [j,D]

@[simp] theorem val_pJz (v z : ℝ) : pJz.val (coord v) z = jz v z := by
  change eval (dz jnum) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [jz,D]

@[simp] theorem val_pJzz (v z : ℝ) : pJzz.val (coord v) z = jzz v z := by
  change eval (dz (dz jnum)) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [jzz,D]

@[simp] theorem val_pP (v z : ℝ) : pP.val (coord v) z = p v z := by
  change eval pnum (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [p,D]

@[simp] theorem val_pPz (v z : ℝ) : pPz.val (coord v) z = pz v z := by
  change eval (dz pnum) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [pz,D]

@[simp] theorem val_pPzz (v z : ℝ) : pPzz.val (coord v) z = pzz v z := by
  change eval (dz (dz pnum)) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [pzz,D]

def Row.vec (r : Row) : Fin 3 → ℝ := ![unit r.a,unit r.b,unit r.c]
def Rows.mat (p : Rows) : Fin 3 → Fin 3 → ℝ := ![p.x.vec,p.y.vec,p.z.vec]
def Rows.shift (p : Rows) : Fin 3 → ℝ := ![unit p.x.y,unit p.y.y,unit p.z.y]

theorem Rows.loss_eq (p : Rows) : Wide.loss p.mat = p.loss / (1000000000000:ℝ) := by
  simp [Wide.loss,Wide.residual,Rows.mat,Row.vec,unit,Fin.sum_univ_three,Rows.loss]
  ring

@[simp] theorem val_pBudget (τ : ℤ) (p : Rows) (u z : ℝ) :
    (pBudget τ p).val u z = unit τ - Wide.loss p.mat := by
  change eval [[1000000*τ-p.loss]] u z / ((1000000000000:ℕ):ℝ) = _
  rw [Rows.loss_eq]
  norm_num [eval,ueval,unit]
  ring

@[simp] theorem val_pSlope (f e m : ℤ) (v z : ℝ) :
    (pSlope f e m).val (coord v) z =
      Wide.grad lo (59/200) hz gz jz pz v (unit f) (unit e) (unit m) z := by
  simp [pSlope,Wide.grad]

@[simp] theorem val_pCurv (f e m : ℤ) (v z : ℝ) :
    (pCurv f e m).val (coord v) z =
      Wide.curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v (unit f) (unit e) (unit m) z := by
  simp [pCurv,Wide.curv,Wide.grad]
  ring

@[simp] theorem Row.val_sq (r : Row) (s : Form) (v z : ℝ) :
    (r.sq s).val (coord v) z =
      ((∑ k, r.vec k * Wide.slopes gz jz pz v z k) - unit r.y * s.val (coord v) z)^2 := by
  simp [Row.sq,Row.vec,Fin.sum_univ_three,pow_two]

theorem rank_of_positive {τ f e m : ℤ} {P : Rows} {v z : ℝ}
    (hc : 0 < (pRank τ f e m P).val (coord v) z) :
    Wide.rankAt lo (59/200) hz hzz gz gzz jz jzz pz pzz v z (unit τ) P.mat P.shift
      (unit f) (unit e) (unit m) := by
  apply sub_pos.mp
  simpa [pRank,Wide.rankAt,Rows.mat,Rows.shift,Fin.sum_univ_three] using hc

end
end Spencer.Empirical.A269956.Check
