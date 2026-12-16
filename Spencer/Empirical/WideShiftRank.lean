module

public import Spencer.Empirical.WideShift
public import Spencer.Empirical.WideShape

@[expose] public section

/-! # The rank budget supplies the upper bound on the shift

The one-row sample at zero has an admissible mean at every resource
level. Applying the rank budget there avoids an extra polynomial test.
-/

open Finset Set
namespace Spencer.Empirical.Wide

variable {lo r : ℝ} {β β' L Lp : ℝ → ℝ}
  {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}

theorem Shift.of_rank (s : Shape lo r L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hr : Rank lo r β β' h hz hzz g gz gzz j jz jzz p pz pzz)
    (hl : lo < r) (hn : 0.65 ≤ 18*lo) (h0 : β lo = 0)
    (hd : ∀ v, HasDerivAt β (β' v) v) (hs : Differentiable ℝ β')
    (hp : ∀ v ∈ Icc lo r, β' v ∈ Ico (0:ℝ) 18) :
    Shift lo r β β' := by
  refine ⟨hl,hn,h0,?_,hd,hs,hp⟩
  intro v hv'
  have hv0 : 0 ≤ v := by linarith only [hn,hv'.1]
  have hr0 : 0 < r := by linarith only [hn,hl]
  obtain ⟨_,τ,hτ,_,ht,_⟩ := hr v hv' (n := 1) (by decide) (fun _ => 0)
    (fun _ => by simp) (by simpa [s.h_zero v hv'] using hv0) 0 0 0
    (by simp [s.g_zero v hv']) (by simp [s.j_zero v hv']) (by simp [s.p_zero v hv'])
  have hx : r ≤ 1 - β v := by
    simpa only [one_mul] using (le_div_iff₀ hr0).mp (sub_nonneg.mp (hτ.trans ht))
  linarith only [hx,hr0]

end Spencer.Empirical.Wide
