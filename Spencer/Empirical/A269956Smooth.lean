module

public import Spencer.Empirical.A269956Data
public import Spencer.Empirical.WideData
public import Spencer.Global.BivarJets

@[expose] public section

/-! # Regularity of the four empirical shape polynomials -/

namespace Spencer.Empirical.A269956
open Spencer.Global

theorem smooth_h : MovingSmooth L Lp h hv hz hzz := by
  have hh := Bivar.movingSmooth_eval Lnum hnum lo Δ D D
  simp only [div_div] at hh
  exact hh

theorem smooth_g : MovingSmooth L Lp g gv gz gzz := by
  have hg := Bivar.movingSmooth_eval Lnum gnum lo Δ D D
  simp only [div_div] at hg
  exact hg

theorem smooth_j : MovingSmooth L Lp j jv jz jzz := by
  have hj := Bivar.movingSmooth_eval Lnum jnum lo Δ D D
  simp only [div_div] at hj
  exact hj

theorem smooth_p : MovingSmooth L Lp p pv pz pzz := by
  have hp := Bivar.movingSmooth_eval Lnum pnum lo Δ D D
  simp only [div_div] at hp
  exact hp

theorem curv_continuous (v f e m : ℝ) :
    Continuous (fun z => Wide.curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m z) := by
  have hc (a : Bivar.B) : Continuous (fun z => Bivar.eval a (coord v) z / D) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((Bivar.hasDerivAt_eval_z a (coord v) z).div_const D).continuousAt
  have hw (a : Bivar.B) : Continuous (fun z =>
      Bivar.eval (Bivar.dz a) (coord v) z / D +
      2*z*(Bivar.eval (Bivar.dz (Bivar.dz a)) (coord v) z / D)) :=
    (hc (Bivar.dz a)).add ((continuous_const.mul continuous_id).mul
      (hc (Bivar.dz (Bivar.dz a))))
  exact (hw hnum).add (continuous_const.mul (((continuous_const.mul (hw gnum)).add
    (continuous_const.mul (hw jnum))).add (continuous_const.mul (hw pnum))))

end Spencer.Empirical.A269956
