module

public import Spencer.Legendre.Finish
public import Spencer.Legendre.Switch

@[expose] public section

/-! # A uniform transition criterion for the empirical early barrier -/
open Set Finset
noncomputable section
namespace Spencer.Legendre
open Global.R295

theorem square_of_early {m : Base} {a b l k E : ℝ}
    (p : Compact m a b l k E rule295Vertex)
    (R : Profile) {C v T H β L : ℝ} {h : ℝ → ℝ}
    (hC : 2 ≤ C) (hfour : (52:ℝ) ≤ C^4) (hv : 0.65 ≤ 18*v)
    (hβ : β < v) (hT : T^2*v ≤ C^2*Round.gamma) (ht : T ≤ b)
    (ha : a ≤ T-H) (hH : 0 ≤ H) (hL : L ≤ v*H^2) (h₀ : h 0 = 0)
    (hswitch : ∀ x ∈ Icc (0:ℝ) H, m.p (T-x) + m.p (min b (T+x)) <
      β + (1-β/v)*h (v*x^2/L))
    (hearly : ∀ {n : ℕ}, 18 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |A i j| ≤ 1) → ∀ u ∈ cube n, v < R.value u →
      ∃ x ∈ cube n, R.value x = v ∧ (∀ i, (shifted A u x i)^2 ≤ L) ∧
        (∑ i, h ((shifted A u x i)^2 / L)) ≤ n*v)
    (n : ℕ) : Linear.Bound n n (C*√(n:ℝ)) := by
  have hv' : 0 < v := by linarith only [hv]
  have hC' : 0 < C := by linarith only [hC]
  have hh : T ≤ C * √Round.gamma / √v := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hv')]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,mul_pow C,Real.sq_sqrt hv'.le,
      Real.sq_sqrt (by norm_num [Round.gamma] : 0 ≤ Round.gamma)]
    exact hT
  obtain ⟨hd,hp⟩ := p.zero_inputs hβ hh ht ha hH h₀ hswitch
  refine p.barrier.square rfl R hC hfour hv hd hp ?_ n
  intro n hn A ha' u hu ho
  obtain ⟨x,hx,hv₀,hb,hs⟩ := hearly hn A ha' u hu ho
  exact ⟨x,hx,hv₀,p.transfer (by omega) hv' hβ hh ht ha hH hL hswitch (shifted A u x) hb hs⟩

end Spencer.Legendre
