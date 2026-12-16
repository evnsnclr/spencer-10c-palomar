module

public import Spencer.Empirical.WideShape
public import Spencer.Global.MovingBase

@[expose] public section

/-! # Continuous threshold reduction for the empirical prices -/
open Set
noncomputable section
namespace Spencer.Empirical.Wide
open Global Global.Moving
variable {lo : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}

theorem anti_L (s : MovingSmooth L Lp h hv hz hzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz) : AntitoneOn L (Icc lo (59/200)) := by
  refine (strictAntiOn_of_deriv_neg (convex_Icc lo (59/200)) (cont_L s).continuousOn ?_).antitoneOn
  intro v hv'
  rw [(s.L_deriv v).deriv]
  exact shape.Lp_neg v (interior_subset hv')

theorem pos_L (s : MovingSmooth L Lp h hv hz hzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    {v : ℝ} (hv' : v ∈ Icc lo (59/200)) : 0 < L v :=
  lt_of_lt_of_le shape.L_pos ((anti_L s shape) hv' (right_mem_Icc.mpr (hv'.1.trans hv'.2)) hv'.2)

theorem range_h (s : MovingSmooth L Lp h hv hz hzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    {v z : ℝ} (hv' : v ∈ Icc lo (59/200)) (hz' : z ∈ Icc (0 : ℝ) 1) :
    h v z ∈ Icc (0 : ℝ) (h v 1) := by
  have hc : Continuous (h v) := continuous_iff_continuousAt.mpr
    fun z => (s.h_deriv v z).continuousAt
  have hm : MonotoneOn (h v) (Icc 0 1) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn ?_).monotoneOn
    intro z hz'
    rw [(s.h_deriv v z).deriv]
    exact shape.hz_pos v hv' z (interior_subset hz')
  constructor
  · rw [← shape.h_zero v hv']
    exact hm (left_mem_Icc.mpr zero_le_one) hz' hz'.1
  · exact hm hz' (right_mem_Icc.mpr zero_le_one) hz'.2

theorem range_frac (s : MovingSmooth L Lp h hv hz hzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    {v y : ℝ} (hv' : v ∈ Icc lo (59/200)) (hy : y^2 ≤ L v) :
    frac L v y ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg y) (pos_L s shape hv').le, (div_le_one (pos_L s shape hv')).mpr hy⟩


theorem extra_nonneg {v : ℝ} (hv' : v ∈ Icc lo (59/200)) (f e m : ℝ) :
    0 ≤ extra lo (59/200) v f e m := by
  have := sub_nonneg.mpr hv'.1
  unfold extra progress
  exact div_nonneg (mul_nonneg (div_nonneg this (sub_nonneg.mpr (hv'.1.trans hv'.2))) (by positivity)) (by norm_num)

private theorem smaller {v f e m z t c d ℓ μ ν ω q : ℝ} (hq : 0 ≤ q) (hcd : c ≤ d)
    (hp : 0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m z t d ℓ μ ν ω q) :
    0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m z t c ℓ μ ν ω q := by
  unfold surplus at *
  linarith only [hp,hcd,mul_le_mul_of_nonneg_left hcd hq]

private theorem low {v f e m z t u ℓ μ ν ω q : ℝ} (hq : 0 ≤ q)
    (hv' : v ≤ (59/200)) (htu : t ≤ u)
    (hp : 0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m z u u ℓ μ ν ω q) :
    0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m z t t ℓ μ ν ω q := by
  have h : 0 ≤ 1+q-v*(1+q/(59/200)) := by
    linarith only [hv',mul_le_mul_of_nonneg_left hv' hq]
  unfold surplus at *
  linarith only [hp,mul_nonneg h (sub_nonneg.mpr htu)]


private theorem high {v f e m z t u c ℓ μ ν ω q : ℝ} (hq : 0 ≤ q) (hut : u ≤ t)
    (hh : 0 ≤ h v z + extra lo (59/200) v f e m)
    (hp : 0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m z u c ℓ μ ν ω q) :
    0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m z t c (ℓ+(1+q/(59/200))*(t-u)) μ ν ω q := by
  unfold surplus at *
  linarith only [hp,mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1+q/(59/200))
    (sub_nonneg.mpr hut)) hh]

private theorem high_fixed {v f e m t u ℓ μ ν ω q : ℝ} (hq : (11/50) ≤ q) (hut : u ≤ t)
    (hh : (141/200) ≤ h v 1 + extra lo (59/200) v f e m)
    (hp : 0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m 1 u u ℓ μ ν ω q) :
    0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m 1 t t (ℓ+(1+q/(59/200))*(t-u)) μ ν ω q := by
  have hq' : 0 ≤ 1+q/(59/200) := by linarith
  have he : 0 ≤ (1+q/(59/200))*(h v 1+extra lo (59/200) v f e m)-(1+q) := by
    linarith only [hq,mul_le_mul_of_nonneg_left hh hq']
  unfold surplus at *
  linarith only [hp,mul_nonneg he (sub_nonneg.mpr hut)]


/-- Intermediate values of the continuous curvature realize the middle cutoffs.
The two unbounded regimes are controlled by the tangents at the endpoints. -/
theorem all_prices (s : MovingSmooth L Lp h hv hz hzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    {v f e m : ℝ} (hv' : v ∈ Icc lo (59/200)) (hf : f ∈ Icc (-0.2:ℝ) 0.8)
    (pr : Prices lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hc : Continuous (curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m)) (t : ℝ) :
    ∃ ℓ μ ν ω q : ℝ, 0 ≤ q ∧ q ≤ 4 ∧
      ∀ z ∈ Icc (0:ℝ) 1, ∀ c : ℝ, c ≤ t →
        (z ≠ 1 → c ≤ curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m z) →
        0 < surplus lo (59/200) L Lp h hv hz g gv gz j jv jz p pv pz v f e m z t c ℓ μ ν ω q := by
  let W := curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m
  by_cases ht : t ≤ W 0
  · obtain ⟨ℓ,μ,ν,ω,q,hq,hq',_,hp⟩ := pr v hv' f hf e m 0 (left_mem_Icc.mpr zero_le_one)
    refine ⟨ℓ,μ,ν,ω,q,hq,hq',?_⟩
    intro z hz' c hct _
    exact smaller hq hct (low hq hv'.2 ht ((hp z hz').2 hz'.1))

  by_cases hu : W 1 ≤ t
  · obtain ⟨ℓ,μ,ν,ω,q,hq,hq',hq1,hp⟩ := pr v hv' f hf e m 1 (right_mem_Icc.mpr zero_le_one)
    refine ⟨ℓ+(1+q/(59/200))*(t-W 1),μ,ν,ω,q,hq,hq',?_⟩
    intro z hz' c hct hw
    by_cases heq : z = 1
    · subst z
      have hh := le_add_of_le_of_nonneg (shape.fixed v hv') (extra_nonneg hv' f e m)
      exact smaller hq hct (high_fixed (by simpa only [show (0.22:ℝ) = 11/50 by norm_num] using (hq1 rfl)) hu (by simpa only [show (0.705:ℝ) = 141/200 by norm_num] using hh) ((hp 1 hz').2 le_rfl))
    have hh := add_nonneg (range_h s shape hv' hz').1 (extra_nonneg hv' f e m)
    exact smaller hq (hw heq) (high hq hu hh ((hp z hz').1 hz'.2))
  obtain ⟨ξ,hξ,hW⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show t ∈ Icc (W 0) (W 1) from ⟨le_of_not_ge ht,le_of_not_ge hu⟩)
  obtain ⟨ℓ,μ,ν,ω,q,hq,hq',_,hp⟩ := pr v hv' f hf e m ξ hξ
  subst t
  refine ⟨ℓ,μ,ν,ω,q,hq,hq',?_⟩
  intro z hz' c hct hw
  rcases lt_or_ge z ξ with h | h
  · exact smaller hq (hw (h.trans_le hξ.2).ne) ((hp z hz').1 h.le)
  exact smaller hq hct ((hp z hz').2 h)

end Spencer.Empirical.Wide

