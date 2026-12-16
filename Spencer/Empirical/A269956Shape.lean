module

public import Spencer.Empirical.A269956ShapeCheck
public import Spencer.Empirical.A269956ShiftDeriv
public import Spencer.Empirical.WideShiftRank
public import Spencer.Global.BivarFast

@[expose] public section

/-! # Shape and inverse-coordinate conditions for the three-moment barrier -/

open Set
namespace Spencer.Empirical.A269956
open Spencer.Global.Bivar Spencer.Global.Bivar.Price

namespace Geometry

private theorem project_eval (p : B) (u : ℝ) : ueval (project p) u = eval p u 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change ueval (a.headD 0 :: project p) u = _
    rw [ueval,eval,ueval_zero,ih]

theorem end_pos : 0 < L (59/200) := by
  have e : (project Lnum).sum > 0 := by decide +kernel
  rw [L,show coord (59/200) = 1 by norm_num [coord,lo,Δ],← project_eval,ueval_one]
  exact div_pos (by exact_mod_cast e) (by norm_num [D])

theorem coord_cut {v : ℝ} (hv' : v ∈ Icc lo (59/200)) :
    coord v ∈ Icc (cut 0) (cut 10000) := by
  simp only [coord,cut_zero,cut_one,mem_Icc]
  have hΔ : 0 < Δ := by norm_num [Δ]
  refine ⟨div_nonneg (sub_nonneg.mpr hv'.1) hΔ.le, (div_le_one hΔ).mpr ?_⟩
  have he : lo + Δ = 59 / 200 := by norm_num [lo,Δ]
  linarith only [he,hv'.2]

theorem zero (q : B) (hq : shiftZ (q.map List.tail) = q) (v : ℝ) :
    eval q (coord v) 0 / D = 0 := by
  rw [← hq,eval_shiftZ,zero_mul,zero_div]

@[simp] theorem val_pLp (v z : ℝ) : pLp.val (coord v) z = Lp v := by
  change eval (zzero (dx Lnum)) (coord v) z / ((24040685030000:ℕ):ℝ) = _
  rw [eval_zzero]
  norm_num [Lp,D,Δ]

@[simp] theorem val_pSigma (v z : ℝ) : pSigma.val (coord v) z = σp v := by
  change eval (zzero (dx σnum)) (coord v) z / ((24040685030000:ℕ):ℝ) = _
  rw [eval_zzero]
  norm_num [σp,D,Δ]

@[simp] theorem val_pH1 (v z : ℝ) : pH1.val (coord v) z = h v 1 := by
  change eval (zones hnum) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  rw [eval_zones]
  norm_num [h,D]

@[simp] theorem val_pHz (v z : ℝ) : pHz.val (coord v) z = hz v z := by
  change eval (dz hnum) (coord v) z / ((100000000000000:ℕ):ℝ) = _
  norm_num [hz,D]

end Geometry
open Geometry

theorem shape : Wide.Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz where
  L_pos := end_pos
  Lp_neg v hv' := by
    simpa using scan_pos check_Lp (coord_cut hv') (show (0:ℝ) ∈ Icc 0 1 by simp)
  h_zero v _ := Geometry.zero hnum (by decide +kernel) v
  g_zero v _ := Geometry.zero gnum (by decide +kernel) v
  j_zero v _ := Geometry.zero jnum (by decide +kernel) v
  p_zero v _ := Geometry.zero pnum (by decide +kernel) v
  hz_pos _ hv' _ hz' := by simpa using scan_pos check_Hz (coord_cut hv') hz'
  fixed v hv' := by
    have hp := scan_pos check_Fixed (coord_cut hv') (show (0:ℝ) ∈ Icc 0 1 by simp)
    simp [pFixed] at hp
    linarith only [hp]

theorem shift_zero : σ lo = 0 := by
  rw [σ, show coord lo = 0 by simp [coord]]
  norm_num [σnum,eval,ueval]

theorem shift_slow (v : ℝ) (hv' : v ∈ Icc lo (59/200)) : σp v ∈ Ico (0:ℝ) 18 := by
  have hp := scan_pos check_Sigma (coord_cut hv') (show (0:ℝ) ∈ Icc 0 1 by simp)
  have hs := scan_pos check_Slow (coord_cut hv') (show (0:ℝ) ∈ Icc 0 1 by simp)
  exact ⟨by simpa using hp.le,by simpa [pSlow] using hs⟩

theorem shift_of_rank (hr : Wide.Rank lo (59/200) σ σp h hz hzz g gz gzz j jz jzz p pz pzz) :
    Wide.Shift lo (59/200) σ σp :=
  Wide.Shift.of_rank shape hr (by norm_num [lo]) (by norm_num [lo])
    shift_zero shift_smooth shift_diff shift_slow

end Spencer.Empirical.A269956
