module

public import Spencer.Empirical.WideSum
public import Spencer.Empirical.WideShift
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # Attainment for the empirical barrier -/
open Finset Set Module
noncomputable section
namespace Spencer.Empirical.Wide
open Global (MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {v f e m : ℝ} {z : Fin n → ℝ}
variable {lo : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
open Global.Moving (cont_L)
variable {β β' : ℝ → ℝ}
variable {X : Type*} {H : Set X} {U : X → ℝ} {Y : X → Fin n → ℝ}

def feasible (H : Set X) (U : X → ℝ) (Y : X → Fin n → ℝ)
    (lo : ℝ) (β L : ℝ → ℝ) (h g j p : ℝ → ℝ → ℝ) (x : X) (v : ℝ) : Prop :=
  x ∈ H ∧ v ∈ Icc lo (59/200) ∧ U x = offset n β v ∧
    (∀ i, Y x i ^ 2 ≤ L v) ∧ objective lo (59/200) L h g j p v (Y x) ≤ 0

theorem initial (ss : Shift lo (59/200) β β') (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hv' : v ∈ Icc lo (59/200)) {y : Fin n → ℝ} (hy : ∀ i, y i = 0) :
    objective lo (59/200) L h g j p v y ≤ 0 := by
  have he : moment L g v y = 0 := by
    simp [moment,hy,frac,shape.g_zero v hv']
  have hj : moment L j v y = 0 := by
    simp [moment,hy,frac,shape.j_zero v hv']
  have hp : moment L p v y = 0 := by
    simp [moment,hy,frac,shape.p_zero v hv']
  refine sum_nonpos fun i _ => ?_
  simp only [he,hj,hp,hy,frac,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,shape.h_zero v hv',extra,mul_zero,add_zero]
  linarith only [hv'.1,ss.lo_pos]


variable [TopologicalSpace X]

theorem objective_cont (sh : MovingSmooth L Lp h hv hz hzz) (sg : MovingSmooth L Lp g gv gz gzz)
    (sj : MovingSmooth L Lp j jv jz jzz) (sp : MovingSmooth L Lp p pv pz pzz)
    {x : X} (hU : ContinuousAt U x) (hY : ∀ i, ContinuousAt (fun t => Y t i) x)
    (hL : 0 < L (U x)) :
    ContinuousAt (fun t => objective lo (59/200) L h g j p (U t) (Y t)) x := by
  have hf (i : Fin n) : ContinuousAt (fun t => frac L (U t) (Y t i)) x :=
    ((hY i).pow 2).div ((cont_L sh).continuousAt.comp hU) hL.ne'
  have he : ContinuousAt (fun t => moment L g (U t) (Y t)) x := by
    unfold moment
    apply ContinuousAt.div_const
    exact tendsto_finsetSum _ fun i _ =>
      sg.h_cont.continuousAt.comp (hU.prodMk_nhds (hf i))
  have hj : ContinuousAt (fun t => moment L j (U t) (Y t)) x := by
    unfold moment
    apply ContinuousAt.div_const
    exact tendsto_finsetSum _ fun i _ =>
      sj.h_cont.continuousAt.comp (hU.prodMk_nhds (hf i))
  have hp : ContinuousAt (fun t => moment L p (U t) (Y t)) x := by
    unfold moment
    apply ContinuousAt.div_const
    exact tendsto_finsetSum _ fun i _ =>
      sp.h_cont.continuousAt.comp (hU.prodMk_nhds (hf i))
  have hB : ContinuousAt (fun t => extra lo (59/200) (U t) (moment L g (U t) (Y t)) (moment L j (U t) (Y t)) (moment L p (U t) (Y t))) x :=
    ((((hU.sub continuousAt_const).div_const _).mul (((he.pow 2).add (hj.pow 2)).add (hp.pow 2))).div_const _)
  unfold objective
  refine tendsto_finsetSum _ fun i _ => ?_
  have hh : ContinuousAt (fun t => h (U t) (frac L (U t) (Y t i))) x :=
    sh.h_cont.continuousAt.comp (hU.prodMk_nhds (hf i))
  exact (hh.add hB).sub hU


theorem min_exists (sh : MovingSmooth L Lp h hv hz hzz) (sg : MovingSmooth L Lp g gv gz gzz)
    (sj : MovingSmooth L Lp j jv jz jzz) (sp : MovingSmooth L Lp p pv pz pzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (ss : Shift lo (59/200) β β')
    (hH : IsCompact H) (hU : Continuous U) (hY : ∀ i, Continuous fun x => Y x i)
    (h0 : ∃ x v, feasible H U Y lo β L h g j p x v) :
    ∃ x v, feasible H U Y lo β L h g j p x v ∧
      ∀ x' v', feasible H U Y lo β L h g j p x' v' → v ≤ v' := by
  let S := {a : X × ℝ | a.2 ∈ Icc lo (59/200) ∧ U a.1 = offset n β a.2 ∧
    ∀ i, Y a.1 i ^ 2 ≤ L a.2}
  have hS : IsClosed S := by
    have he : S = Prod.snd ⁻¹' Icc lo (59/200) ∩
        ({a : X × ℝ | U a.1 = offset n β a.2} ∩
        ⋂ i, {a : X × ℝ | Y a.1 i ^ 2 ≤ L a.2}) := by
      ext x
      simp [S]
    rw [he]
    exact (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_eq (hU.comp continuous_fst) ((ss.continuous_offset n).comp continuous_snd)).inter
        (isClosed_iInter fun i => isClosed_le (((hY i).comp continuous_fst).pow 2)
          ((cont_L sh).comp continuous_snd)))
  let B := fun a : X × ℝ => objective lo (59/200) L h g j p a.2 (Y a.1)
  have hc : ContinuousOn B S := by
    intro a ha
    exact (objective_cont (X:=X × ℝ) (n:=n) (lo:=lo) (U:=Prod.snd) (x:=a) (Y:=fun t => Y t.1) sh sg sj sp continuous_snd.continuousAt
      (fun i => ((hY i).comp continuous_fst).continuousAt)
      (pos_L sh shape ha.1)).continuousWithinAt
  let F := {a : X × ℝ | feasible H U Y lo β L h g j p a.1 a.2}
  have hF : IsCompact F := by
    have he : F = (H ×ˢ Icc lo (59/200)) ∩ {a ∈ S | B a ≤ 0} := by
      ext x
      simp only [F,feasible,S,B,mem_ofPred_eq,mem_inter_iff,mem_prod]
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,⟨h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩,
        fun h => ⟨h.1.1,h.1.2,h.2.1.2.1,h.2.1.2.2,h.2.2⟩⟩
    rw [he]
    exact (hH.prod isCompact_Icc).inter_right (hS.isClosed_le hc continuousOn_const)
  obtain ⟨x,v,hx⟩ := h0
  obtain ⟨a,ha,hm⟩ := hF.exists_isMinOn (show F.Nonempty from ⟨(x,v),hx⟩)
    continuous_snd.continuousOn
  exact ⟨a.1,a.2,ha,fun y w hy => hm (show (y,w) ∈ F from hy)⟩

end Spencer.Empirical.Wide
