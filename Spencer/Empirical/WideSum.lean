module

public import Spencer.Empirical.WidePrices
public import Spencer.Empirical.WideParams

@[expose] public section

/-! # Moment bounds and summation of prices at a contact -/
open Finset Set Module
noncomputable section
namespace Spencer.Empirical.Wide
open Global (MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {v f e m : ℝ} {z : Fin n → ℝ}
variable {lo : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}

theorem moment_sum (hn : 0 < n) (L : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (v : ℝ) (y : Fin n → ℝ) :
    (∑ i, g v (frac L v (y i))) = n * moment L g v y := by
  unfold moment
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem mean_bound (hv' : v ∈ Icc lo (59/200))
    (ho : (∑ i, (h v (z i) + extra lo (59/200) v f e m - v)) ≤ 0) :
    (∑ i, h v (z i)) ≤ n * v := by
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    at ho
  linarith only [ho,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (extra_nonneg hv' f e m)]


theorem fixed_limit (s : MovingSmooth L Lp h hv hz hzz) (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
     (hv' : v ∈ Icc lo (59/200)) (hz' : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hh : (∑ i, h v (z i)) ≤ n * v) {k : ℝ} (hk : n*v < (7/10)*(k-2)) :
    ((univ.filter (fun i => z i = 1)).card : ℝ) < k - 2 := by
  classical
  have hs : (∑ i, if z i = 1 then (7/10:ℝ) else 0) ≤ ∑ i, h v (z i) := by
    refine sum_le_sum fun i _ => ?_
    by_cases he : z i = 1
    · rw [if_pos he,he]
      exact le_trans (by norm_num : (7/10:ℝ) ≤ 0.705) (shape.fixed v hv')
    rw [if_neg he]
    exact (range_h s shape hv' (hz' i)).1
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hs
  linarith only [hs,hh,hk]

theorem price_sum (s : MovingSmooth L Lp h hv hz hzz) (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hn : 0 < n) (hv' : v ∈ Icc lo (59/200)) (hz' : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hf : (∑ i, g v (z i)) = n * f) (he : (∑ i, j v (z i)) = n * e)
    (hm : (∑ i, p v (z i)) = n * m) (hr : f ∈ Icc (-0.2:ℝ) 0.8)
    (pr : Prices lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (ho : (∑ i, (h v (z i) + extra lo (59/200) v f e m - v)) = 0)
    (hc : Continuous (curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m))
    (t : ℝ) (C : Fin n → ℝ) (ht : ∀ i, C i ≤ t)
    (hW : ∀ i, z i ≠ 1 → C i ≤ curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m (z i)) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 4 ∧
      (1+q)*(∑ i, C i) < (∑ i, drift lo (59/200) L Lp hv hz gv gz jv jz pv pz v f e m (z i)) +
        n*v*(1+q/(59/200))*t := by
  obtain ⟨ℓ,μ,ν,ω,q,hq,hq',hp⟩ := all_prices s shape hv' hr pr hc t
  refine ⟨q,hq,hq',?_⟩
  have hs := sum_pos (s:=univ)
    (fun i _ => hp (z i) (hz' i) (C i) (ht i) (hW i)) ⟨⟨0,hn⟩,mem_univ _⟩
  unfold surplus at hs
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,ho,← mul_sum,sum_sub_distrib,hf,← mul_sum,
    sum_sub_distrib,he,← mul_sum,sum_sub_distrib,hm,← mul_sum,sum_sub_distrib] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [hs]

theorem drift_pos (s : MovingSmooth L Lp h hv hz hzz) (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hn : 0 < n) (hv' : v ∈ Icc lo (59/200)) (hz' : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hf : (∑ i, g v (z i)) = n * f) (he : (∑ i, j v (z i)) = n * e)
    (hm : (∑ i, p v (z i)) = n * m) (hr : f ∈ Icc (-0.2:ℝ) 0.8)
    (pr : Prices lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (ho : (∑ i, (h v (z i) + extra lo (59/200) v f e m - v)) = 0)
    (hc : Continuous (curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m))
    (hW : ∀ i, 0 < curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m (z i)) :
    0 < ∑ i, drift lo (59/200) L Lp hv hz gv gz jv jz pv pz v f e m (z i) := by
  obtain ⟨_,_,_,hs⟩ := price_sum s shape hn hv' hz' hf he hm hr pr ho hc 0 (fun _ => 0)
    (fun _ => le_rfl) (fun i _ => (hW i).le)
  simpa using hs

end Spencer.Empirical.Wide

