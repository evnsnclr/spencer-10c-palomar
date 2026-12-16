module

public import Spencer.Empirical.WideBudget
public import Spencer.Empirical.WideSum

@[expose] public section

/-! # Strict spectral trace obstruction at contact -/
open Finset Set Module
noncomputable section
namespace Spencer.Empirical.Wide
open Global (MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {v f e m : ℝ} {z : Fin n → ℝ}
variable {lo : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {β β' : ℝ → ℝ}

/-- No contact point can satisfy all centered second variations. -/
theorem obstruction (s : MovingSmooth L Lp h hv hz hzz) (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (ss : Shift lo (59/200) β β') (rk : Rank lo (59/200) β β' h hz hzz g gz gzz j jz jzz p pz pzz)
    (pr : Prices lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hn : 18 ≤ n) (hv' : v ∈ Icc lo (59/200)) (hz' : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hf : (∑ i, g v (z i)) = n * f) (he : (∑ i, j v (z i)) = n * e)
    (hm : (∑ i, p v (z i)) = n * m)
    (ho : (∑ i, (h v (z i) + extra lo (59/200) v f e m - v)) = 0)
    (hc : Continuous (curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m))
    {a : ℝ} (ha : a = offset n β v)
    (y : Fin n → ℝ) (hy : ∀ i, z i = frac L v (y i))
    (G : E) (b : Fin n → E)
    (hk : 1+n*a ≤ (finrank ℝ E : ℝ)*(59/200))
    (hb : ∀ i, ‖b i‖^2 ≤ (finrank ℝ E : ℝ) - 1 - n*a)
    (hess : ∀ w : E, inner ℝ G w = 0 →
      (∀ i, z i = 1 → inner ℝ (b i) w = 0) →
      (∑ i, (y i * grad lo (59/200) hz gz jz pz v f e m (z i)) * inner ℝ (b i) w) = 0 ∧
      rate n β' v * (∑ i, drift lo (59/200) L Lp hv hz gv gz jv jz pv pz v f e m (z i)) * ‖w‖^2 ≤
        (∑ i, curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m (z i) * (inner ℝ (b i) w)^2) +
          2 * progress lo (59/200) v / (n * L v) *
          ∑ l : Fin 3, (∑ i, (y i * slopes gz jz pz v (z i) l) * inner ℝ (b i) w)^2) :
    False := by
  classical
  let k : ℝ := finrank ℝ E
  let N : ℝ := k-1-n*a
  let D := ∑ i, drift lo (59/200) L Lp hv hz gv gz jv jz pv pz v f e m (z i)
  let W := fun i => curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m (z i)
  let ξ := rate n β' v * D
  let t := ξ / N
  have hn₀ : 0 < n := by omega
  obtain ⟨hr,τ,_,ht₁,ht₂,X,Y,hτ,hrank⟩ := rk v hv' hn₀ z hz' (mean_bound hv' ho.le)
    f e m hf he hm
  have hw (i) : 0 < W i := (hrank _ (hz' i)).1
  have hp : 0 < N := (spare ss hn hv' ha hk).1
  have hξ : 0 < ξ := mul_pos (ss.rate_pos hn hv')
    (drift_pos s shape hn₀ hv' hz' hf he hm hr pr ho hc hw)
  have ht : 0 < t := div_pos hξ hp
  have htN : t * N = ξ := div_mul_cancel₀ _ hp.ne'
  let S := univ.filter fun i => z i = 1 ∨ t ≤ W i
  let C := fun i => if i ∈ S then 0 else max 0 (W i)
  let T := fun i => (if i ∈ S then t else 0) + C i
  have hT (i : Fin n) : T i ≤ t := by
    by_cases h : i ∈ S
    · simp [T,C,h]
    have hw : ¬t ≤ W i := fun h' => h (mem_filter.mpr ⟨mem_univ _,Or.inr h'⟩)
    simpa [T,C,h] using max_le ht.le (not_le.mp hw).le
  have hW (i : Fin n) (hi : z i ≠ 1) : T i ≤ W i := by
    by_cases h : i ∈ S
    · simpa [T,C,h] using (mem_filter.mp h).2.resolve_left hi
    simp [T,C,h,max_eq_right (hw i).le]
  obtain ⟨q,hq,_,hs⟩ := price_sum s shape hn₀ hv' hz' hf he hm hr pr ho hc t T hT hW
  have hcut : (k-1-τ-S.card)*ξ ≤ (∑ i, C i) * N := by
    let H := fun i => grad lo (59/200) hz gz jz pz v f e m (z i)
    let P := fun l i => slopes gz jz pz v (z i) l
    have hu : 0 ≤ progress lo (59/200) v :=
      div_nonneg (sub_nonneg.mpr hv'.1) (sub_nonneg.mpr ss.range.le)
    have heq (i) : C i = if i ∈ S then 0 else W i := by
      simp only [C,max_eq_right (hw i).le]
    simp only [heq]
    refine scaledCut G b W z y H P X Y S hξ hn₀ (pos_L s shape hv') hu hb
      (fun i _ => hw i) hy hτ (fun i _ => (hrank _ (hz' i)).2) ?_ ?_
    · intro w hwG hwS
      exact (hess w hwG fun i hi => hwS i (mem_filter.mpr ⟨mem_univ _,Or.inl hi⟩)).1
    · intro w hwG hwS
      exact (hess w hwG fun i hi => hwS i (mem_filter.mpr ⟨mem_univ _,Or.inl hi⟩)).2

  have hl : (k-1-τ)*t ≤ ∑ i, T i := by
    have hcut' : (k-1-τ-S.card)*t ≤ ∑ i, C i := by
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [mul_assoc,htN]
      exact hcut
    have hsum : (∑ i, T i) = S.card * t + ∑ i, C i := by
      simp [T,sum_add_distrib]
    linarith only [hsum,hcut']
  have hbudget := rank_budget ss hn₀ hv' ha hk hq ht₁ ht₂
  exact discount (ss.rate_pos hn hv') hq ht ((mul_comm N t).trans htN) hl hs hbudget

end Spencer.Empirical.Wide
