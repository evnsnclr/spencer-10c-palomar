module

public import Spencer.Empirical.CubicModel

@[expose] public section

/-! # The price coefficients evaluate to the required shifted curvature test -/
namespace Spencer.Empirical.Cubic.Price
open Set Spencer.Global.Bivar Spencer.Empirical.Trivariate

variable {S : Source} (A : Chart S) (P : Panel) (M N : Mode) (v f e m ξ s : ℝ)

theorem Chart.pos_delta : 0 < A.Δ := by
  rw [← A.hΔ]
  exact div_pos (by exact_mod_cast S.hw) (by exact_mod_cast S.hs)

theorem val_V : (v₀ S).val (A.coord v) ξ s = v := by
  rw [v₀,Scaled.val_input]
  simp only [eval,ueval,Int.cast_natCast,mul_zero,add_zero]
  rw [add_div,A.hlo,mul_div_assoc,A.hΔ,Chart.coord,div_mul_cancel₀ _ A.pos_delta.ne']
  ring

theorem val_U : u₀.val (A.coord v) ξ s = A.coord v := by
  rw [u₀,Scaled.val_input]
  simp [eval,ueval]
theorem val_Z : (z₀ M).val (A.coord v) ξ s = M.arg ξ s := by
  rw [z₀,Scaled.val_input]
  simp [eval,ueval]
theorem val_l : (l₀ S).val (A.coord v) ξ s = A.L v := by
  rw [l₀,Scaled.val_input,eval_trimB,eval_zzero,A.hd]
  rfl
theorem val_lp : (lp₀ S).val (A.coord v) ξ s = A.Lp v := by
  rw [lp₀,Scaled.val_input,eval_trimB,eval_zzero,A.hdv]
  rfl

theorem val_h : (h₀ S M).val (A.coord v) ξ s = A.h v (M.arg ξ s) := by
  rw [h₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_hv : (hv₀ S M).val (A.coord v) ξ s = A.hv v (M.arg ξ s) := by
  rw [hv₀,Scaled.val_input,eval_trimB,A.hdv]
  rfl

theorem val_hz : (hz₀ S M).val (A.coord v) ξ s = A.hz v (M.arg ξ s) := by
  rw [hz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_hzz : (hzz₀ S M).val (A.coord v) ξ s = A.hzz v (M.arg ξ s) := by
  rw [hzz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_g : (g₀ S M).val (A.coord v) ξ s = A.g v (M.arg ξ s) := by
  rw [g₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_gv : (gv₀ S M).val (A.coord v) ξ s = A.gv v (M.arg ξ s) := by
  rw [gv₀,Scaled.val_input,eval_trimB,A.hdv]
  rfl

theorem val_gz : (gz₀ S M).val (A.coord v) ξ s = A.gz v (M.arg ξ s) := by
  rw [gz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_gzz : (gzz₀ S M).val (A.coord v) ξ s = A.gzz v (M.arg ξ s) := by
  rw [gzz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_j : (j₀ S M).val (A.coord v) ξ s = A.j v (M.arg ξ s) := by
  rw [j₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_jv : (jv₀ S M).val (A.coord v) ξ s = A.jv v (M.arg ξ s) := by
  rw [jv₀,Scaled.val_input,eval_trimB,A.hdv]
  rfl

theorem val_jz : (jz₀ S M).val (A.coord v) ξ s = A.jz v (M.arg ξ s) := by
  rw [jz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_jzz : (jzz₀ S M).val (A.coord v) ξ s = A.jzz v (M.arg ξ s) := by
  rw [jzz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_p : (p₀ S M).val (A.coord v) ξ s = A.p v (M.arg ξ s) := by
  rw [p₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_pv : (pv₀ S M).val (A.coord v) ξ s = A.pv v (M.arg ξ s) := by
  rw [pv₀,Scaled.val_input,eval_trimB,A.hdv]
  rfl

theorem val_pz : (pz₀ S M).val (A.coord v) ξ s = A.pz v (M.arg ξ s) := by
  rw [pz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_pzz : (pzz₀ S M).val (A.coord v) ξ s = A.pzz v (M.arg ξ s) := by
  rw [pzz₀,Scaled.val_input,eval_trimB,A.hd]
  rfl

theorem val_half : half.val (A.coord v) ξ s = 1/2 := by
  rw [half,Scaled.val_input]
  norm_num [eval,ueval]
theorem val_fifth : fifth.val (A.coord v) ξ s = 1/5 := by
  rw [fifth,Scaled.val_input]
  norm_num [eval,ueval]
theorem val_rinv : rinv.val (A.coord v) ξ s = 200/59 := by
  rw [rinv,Scaled.val_input]
  norm_num [eval,ueval]
theorem val_slope : (slope S).val (A.coord v) ξ s = 1/(2*A.Δ) := by
  rw [slope,Scaled.val_input,← A.hΔ]
  simp [eval,ueval]
  ring

theorem arg_plain : Mode.plain.arg ξ s = ξ := rfl

noncomputable def linear (P : Panel) (u f e m ξ : ℝ) :=
  P.ℓ₁.val u ξ * f + P.ℓ₂.val u ξ * e + P.ℓ₃.val u ξ * m

noncomputable def ℓ (P : Panel) (u f e m ξ : ℝ) :=
  P.ℓ₀.val u ξ + linear P u f e m ξ

noncomputable def μ (P : Panel) (u f e m ξ : ℝ) :=
  P.μ₀.val u ξ + P.μ₁.val u ξ * f + P.μ₂.val u ξ * e + P.μ₃.val u ξ * m +
    u * f * linear P u f e m ξ / 2

noncomputable def ν (P : Panel) (u f e m ξ : ℝ) :=
  P.ν₀.val u ξ + P.ν₁.val u ξ * f + P.ν₂.val u ξ * e + P.ν₃.val u ξ * m +
    u * e * linear P u f e m ξ / 2

noncomputable def ω (P : Panel) (u f e m ξ : ℝ) :=
  P.ω₀.val u ξ + P.ω₁.val u ξ * f + P.ω₂.val u ξ * e + P.ω₃.val u ξ * m +
    u * m * linear P u f e m ξ / 2

theorem progress_eq : progress A.lo (59/200) v = A.coord v := by
  rw [progress,A.hr,Chart.coord]

set_option maxHeartbeats 6500000 in
theorem identity :
    (coeff S P M N).eval (A.coord v) ξ s f e m =
    A.surplus v f e m (M.arg ξ s) (A.curv v f e m ξ) (A.curv v f e m (N.arg ξ s))
      (ℓ P (A.coord v) f e m ξ) (μ P (A.coord v) f e m ξ)
      (ν P (A.coord v) f e m ξ) (ω P (A.coord v) f e m ξ) (q P (A.coord v) f ξ) := by
  simp only [Coeff.eval,scalar,coeff,R0,R1,R2,R3,R4,R5,R6,R7,R8,R9,sh,sg,sj,sp,wh,wg,wj,wp,q0,q1,F,G,J,K,
    Scaled.val_add,Scaled.val_sub,Scaled.val_mul,Scaled.val_scalar,Scaled.val_lift,
    val_V,val_U,val_Z,val_l,val_lp,val_h,val_hv,val_hz,val_hzz,val_g,val_gv,val_gz,val_gzz,
    val_j,val_jv,val_jz,val_jzz,val_p,val_pv,val_pz,val_pzz,val_half,val_fifth,val_rinv,val_slope,arg_plain,
    Chart.surplus,Chart.curv,Wide.surplus,Wide.curv,Wide.drift,Wide.extra,progress_eq,A.hr,
    ℓ,μ,ν,ω,q,linear]
  push_cast
  ring

end Spencer.Empirical.Cubic.Price
