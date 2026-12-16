module

public import Spencer.Empirical.WideMinimum
public import Spencer.Linear.Descent

@[expose] public section

/-! # Descent to the empirical switching point for shifted rows -/
open Finset Set Module
noncomputable section
namespace Spencer.Empirical.Wide
open Global (MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {v f e m : ℝ} {z : Fin n → ℝ}
variable {lo : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
variable {β β' : ℝ → ℝ}
open Global.R295

theorem full_budget (R : Profile) (x : Fin n → ℝ) (hn : 0 < n) (hx : x ∈ cube n) :
    1+n*R.value x ≤ (finrank ℝ (Profile.Space x) : ℝ)*(59/200) := by
  have hmin : (finrank ℝ (Profile.Space x) : ℝ) * (1 - 0.295) ≤
      (finrank ℝ (Profile.Space x) : ℝ) - 1 - n * R.value x := by
    rw [R.accounting x hn hx,finrank_euclideanSpace]
    have h : (∑ _j : Profile.Active x, (1 - 0.295 : ℝ)) ≤
        ∑ j : Profile.Active x, (1 - R.ρ (x j)) :=
      sum_le_sum fun j _ => sub_le_sub_left (R.bound (x j) (hx j)) 1
    simpa only [sum_const,card_univ,nsmul_eq_mul] using h
  rw [show (0.295:ℝ) = 59/200 by norm_num] at hmin
  linarith only [hmin]

theorem start_budget (R : Profile) (x : Fin n → ℝ) (hn : 0 < n) (hx : x ∈ cube n) :
    R.value x + 1/n ≤ 59/200 := by
  rw [Profile.value,← add_div,sub_add_cancel,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  have hh := sum_le_sum (s:=univ) fun j _ => R.bound (x j) (hx j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith only [hh]


theorem descend (sh : MovingSmooth L Lp h hv hz hzz) (sg : MovingSmooth L Lp g gv gz gzz)
    (sj : MovingSmooth L Lp j jv jz jzz) (sp : MovingSmooth L Lp p pv pz pzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (ss : Shift lo (59/200) β β') (rk : Rank lo (59/200) β β' h hz hzz g gz gzz j jz jzz p pz pzz)
    (pr : Prices lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hc : ∀ v f e m : ℝ, Continuous (curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m))
    (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |A i j| ≤ 1)
    (u : Fin n → ℝ) (hu : u ∈ cube n) (hn : 18 ≤ n) (hU : lo < R.value u) :
    ∃ x ∈ cube n, R.value x = lo ∧
      (∀ i, (shifted A u x i)^2 ≤ L lo) ∧
      (∑ i, h lo ((shifted A u x i)^2 / L lo)) ≤ (n:ℝ)*lo := by
  have hn₀ : 0 < n := by omega
  have hb := start_budget R u hn₀ hu
  obtain ⟨v,hv,hs⟩ := ss.initial hU.le hb
  have h0 : feasible (cube n) R.value (shifted A u) lo β L h g j p u v := by
    refine ⟨hu,hv,hs,?_,initial ss shape hv (shifted_at_center A u)⟩
    intro i
    simpa using (pos_L sh shape hv).le
  obtain ⟨x,v,hx,hm⟩ := min_exists sh sg sj sp shape ss (cube_compact n) R.cont_value
    (cont_shifted A u) ⟨u,v,h0⟩
  have he : v = lo := by
    apply le_antisymm _ hx.2.1.1
    by_contra! ht
    apply no_min sh sg sj sp shape ss rk pr hc hn hx hm ht (R.grad x) (R.vec A x)
      (full_budget R x hn₀ hx.1) (R.vec_budget A x hn₀ hx.1 ha)

    intro w
    exact ⟨R.line x w,by ext; simp [Profile.line],R.line_cube x hx.1 w,
      R.line_value x hn₀ hx.1 w,line_shifted R A u x w⟩
  subst v
  have hsum := hx.2.2.2.2
  exact ⟨x,hx.1,hx.2.2.1.trans (ss.start_eq n),hx.2.2.2.1,
    mean_bound (v:=lo) (h:=h)
      (z:=fun i => frac L lo (shifted A u x i))
      (f:=moment L g lo (shifted A u x))
      (e:=moment L j lo (shifted A u x))
      (m:=moment L p lo (shifted A u x)) hx.2.1 hsum⟩

end Spencer.Empirical.Wide
