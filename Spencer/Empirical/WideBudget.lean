module

public import Spencer.Empirical.WideShift

@[expose] public section

/-! # Two dimension allowances from the same resource shift -/
open Set
noncomputable section
namespace Spencer.Empirical.Wide

variable {n : ℕ} {lo v a k τ q : ℝ} {β β' : ℝ → ℝ}

theorem rank_budget (s : Shift lo (59/200) β β') (hn : 0 < n)
    (hv : v ∈ Icc lo (59/200)) (ha : a = offset n β v)
    (hk : 1+n*a ≤ k*(59/200)) (hq : 0 ≤ q)
    (ht : τ ≤ (1/(59/200)-1)*v*β' v - β v)
    (ht' : τ ≤ (1-β v)/(59/200) - 1) :
    (k-1-n*a)/rate n β' v + n*v*(1+q/(59/200)) ≤ (1+q)*(k-1-τ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he : (n:ℝ)*a = n*v-β v := ha ▸ offset_eq hn β v
  have hb : (1/(59/200)-1)*v*β' v ≤ (k-1-n*a)*(β' v/n) := by
    rw [← mul_div_assoc,le_div_iff₀ hn']
    have hh : (1/(59/200)-1)*(n*v) ≤ k-1-n*a := by
      linarith only [he,hk,s.bound v hv]
    linarith only [mul_le_mul_of_nonneg_right hh (s.slow v hv).1]
  have hr : n*v/(59/200) ≤ k-1-τ := by linarith only [he,hk,ht']
  rw [rate, div_inv_eq_mul]
  linarith only [he,hb,ht,mul_le_mul_of_nonneg_left hr hq]

theorem discount {N u t D T : ℝ} (hu : 0 < u) (hq : 0 ≤ q)
    (ht : 0 < t) (hd : N*t = u*D) (hl : (k-1-τ)*t ≤ T)
    (hs : (1+q)*T < D + n*v*(1+q/(59/200))*t)
    (hr : N/u + n*v*(1+q/(59/200)) ≤ (1+q)*(k-1-τ)) : False := by
  have he : N/u*t = D := by
    rw [div_mul_eq_mul_div,hd,mul_div_cancel_left₀ _ hu.ne']
  linarith only [he,hs,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+q),
    mul_le_mul_of_nonneg_right hr ht.le]

theorem spare (s : Shift lo (59/200) β β') (hn : 18 ≤ n)
    (hv : v ∈ Icc lo (59/200)) (ha : a = offset n β v)
    (hk : 1+n*a ≤ k*(59/200)) :
    0 < k-1-n*a ∧ n*v < (7/10)*(k-2) := by
  have hn' : (18:ℝ) ≤ n := by exact_mod_cast hn
  have h : 0.65 ≤ n*a := s.start.trans
    (mul_le_mul hn' (ha ▸ s.offset_ge hn hv) s.lo_pos.le (Nat.cast_nonneg n))
  have he : (n:ℝ)*a = n*v-β v := ha ▸ offset_eq (show 0 < n by omega) β v
  constructor <;> linarith only [hk,h,he,s.bound v hv]

end Spencer.Empirical.Wide
