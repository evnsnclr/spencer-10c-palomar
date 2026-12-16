module

public import Spencer.Legendre.Margins
public import Spencer.Legendre.Compact

@[expose] public section

/-! # Transfer from the empirical barrier to both signed margins

The early bound may be weak. A strict comparison at every signed pair
starts the terminal descent. The switch resource is a free parameter. -/

open Finset Set
namespace Spencer.Legendre

namespace Barrier
variable (m : Barrier) {c v T H β b L y : ℝ}

private theorem scaled_sq (hv : 0 < v) (y : ℝ) : v * (|y|/√v)^2 = y^2 := by
  rw [div_pow,Real.sq_sqrt hv.le,sq_abs,mul_div_cancel₀ _ hv.ne']

private theorem comparison (hv : 0 < v) (hT : T ≤ c/√v) (ht : T ≤ b)
    (ha : m.a ≤ T-H) (hx : |y|/√v ∈ Icc (0:ℝ) H) :
    m.a ≤ (c-y)/√v ∧ m.a ≤ (c+y)/√v ∧
    m.p ((c-y)/√v) + m.p ((c+y)/√v) ≤
      m.p (T-|y|/√v) + m.p (min b (T+|y|/√v)) := by
  have hp := (Real.sqrt_pos.mpr hv).le
  have hl := ha.trans (sub_le_sub_left hx.2 T)
  have hr : m.a ≤ min b (T+|y|/√v) := le_min
    (by linarith only [ht,hl,hx.1]) (by linarith only [hl,hx.1])
  have h₁ : T-|y|/√v ≤ (c-|y|)/√v := by
    rw [sub_div]
    exact sub_le_sub hT le_rfl
  have h₂ : min b (T+|y|/√v) ≤ (c+|y|)/√v := by
    rw [add_div]
    exact (min_le_right _ _).trans (add_le_add hT le_rfl)
  have low := hl.trans h₁
  refine ⟨low.trans (div_le_div_of_nonneg_right (sub_le_sub_left (le_abs_self y) _) hp),
    low.trans (div_le_div_of_nonneg_right ?_ hp),?_⟩
  · linarith only [neg_abs_le y]
  · have hlr := add_le_add (m.p_anti (mem_Ici.mpr hl) (mem_Ici.mpr low) h₁)
      (m.p_anti (mem_Ici.mpr hr) (mem_Ici.mpr (hr.trans h₂)) h₂)
    rcases le_total 0 y with h|h
    · simpa only [abs_of_nonneg h] using hlr
    · rw [abs_of_nonpos h,sub_neg_eq_add,← sub_eq_add_neg] at hlr
      rw [abs_of_nonpos h]
      exact (add_comm _ _).le.trans hlr

theorem transfer {n : ℕ} (hn : 0 < n) {h : ℝ → ℝ}
    (hv : 0 < v) (hβ : β < v) (hT : T ≤ c/√v) (ht : T ≤ b)
    (ha : m.a ≤ T-H) (hH : 0 ≤ H) (hL : L ≤ v*H^2)
    (hswitch : ∀ x ∈ Icc (0:ℝ) H, m.p (T-x) + m.p (min b (T+x)) <
      β + (1-β/v)*h (v*x^2/L))
    (y : Fin n → ℝ) (ho : ∀ i, y i ^ 2 ≤ L)
    (hs : (∑ i, h (y i ^ 2/L)) ≤ (n:ℝ)*v) :
    (∀ i, m.a ≤ margins c y i / √v) ∧ m.cost v (margins c y) < n := by
  have pair (i : Fin n) : m.a ≤ (c-y i)/√v ∧ m.a ≤ (c+y i)/√v ∧
      m.p ((c-y i)/√v)+m.p ((c+y i)/√v) < β + (1-β/v)*h (y i ^ 2/L) := by
    have hx : |y i|/√v ∈ Icc (0:ℝ) H := by
      refine ⟨by positivity,le_of_sq_le_sq ?_ hH⟩
      apply le_of_mul_le_mul_left _ hv
      rw [scaled_sq hv]
      exact (ho i).trans hL
    obtain ⟨hl,hr,hp⟩ := m.comparison hv hT ht ha hx
    have hc := hswitch _ hx
    rw [scaled_sq hv] at hc
    exact ⟨hl,hr,hp.trans_lt hc⟩
  have hh : ∀ i, m.a ≤ margins c y i / √v := by
    rintro ⟨i,j⟩
    cases i
    · exact (pair j).1
    · exact (pair j).2.1
  refine ⟨hh,(div_lt_iff₀ hv).mpr ((m.score_le_total hh).trans_lt ?_)⟩
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have hsum : m.total (fun i => margins c y i / √v) =
      ∑ i, (m.p ((c-y i)/√v)+m.p ((c+y i)/√v)) := by
    rw [total,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
    simp [margins,add_comm]
  rw [hsum]
  refine lt_of_lt_of_le (sum_lt_sum_of_nonempty hne (fun i _ => (pair i).2.2)) ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have hfac : 0 ≤ 1-β/v := sub_nonneg.mpr ((div_lt_one hv).mpr hβ).le
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hfac))
    (by apply le_of_eq; field_simp; ring)

theorem zero_inputs {h : ℝ → ℝ}
    (hβ : β < v) (hT : T ≤ c/√v) (ht : T ≤ b)
    (ha : m.a ≤ T-H) (hH : 0 ≤ H) (h₀ : h 0 = 0)
    (hswitch : ∀ x ∈ Icc (0:ℝ) H, m.p (T-x) + m.p (min b (T+x)) <
      β + (1-β/v)*h (v*x^2/L)) :
    m.a ≤ c/√v ∧ 2*m.p (c/√v) < v := by
  have hl := ha.trans (sub_le_self T hH)
  have hs : m.p T + m.p T < β := by
    simpa [min_eq_right ht,h₀] using hswitch 0 ⟨le_rfl,hH⟩
  have hp := m.p_anti (mem_Ici.mpr hl) (mem_Ici.mpr (hl.trans hT)) hT
  exact ⟨hl.trans hT,by linarith only [hs,hp,hβ]⟩

end Barrier
end Spencer.Legendre

namespace Spencer.Legendre.Compact
open Global.R295 (VertexRule)

variable {m : Base} {a b l k E : ℝ} {rule : VertexRule}
    (p : Compact m a b l k E rule)
    {c v T H β L : ℝ} {h : ℝ → ℝ}
include p

lemma on_compact (ht : T ≤ b)
    (hswitch : ∀ x ∈ Icc (0:ℝ) H, m.p (T-x) + m.p (min b (T+x)) <
      β + (1-β/v)*h (v*x^2/L)) :
    ∀ x ∈ Icc (0:ℝ) H, p.barrier.p (T-x) + p.barrier.p (min b (T+x)) <
      β + (1-β/v)*h (v*x^2/L) := by
  intro x hx
  change (m.extend b l k).p _ + (m.extend b l k).p _ < _
  rw [Base.extend_p _ ((sub_le_self _ hx.1).trans ht),Base.extend_p _ (min_le_left _ _)]
  exact hswitch x hx

theorem transfer {n : ℕ} (hn : 0 < n)
    (hv : 0 < v) (hβ : β < v) (hT : T ≤ c/√v) (ht : T ≤ b)
    (ha : a ≤ T-H) (hH : 0 ≤ H) (hL : L ≤ v*H^2)
    (hswitch : ∀ x ∈ Icc (0:ℝ) H, m.p (T-x) + m.p (min b (T+x)) <
      β + (1-β/v)*h (v*x^2/L))
    (y : Fin n → ℝ) (ho : ∀ i, y i ^ 2 ≤ L)
    (hs : (∑ i, h (y i ^ 2/L)) ≤ (n:ℝ)*v) :
    (∀ i, a ≤ margins c y i / √v) ∧ p.barrier.cost v (margins c y) < n :=
  p.barrier.transfer hn hv hβ hT ht ha hH hL (p.on_compact ht hswitch) y ho hs

theorem zero_inputs (hβ : β < v) (hT : T ≤ c/√v) (ht : T ≤ b)
    (ha : a ≤ T-H) (hH : 0 ≤ H) (h₀ : h 0 = 0)
    (hswitch : ∀ x ∈ Icc (0:ℝ) H, m.p (T-x) + m.p (min b (T+x)) <
      β + (1-β/v)*h (v*x^2/L)) :
    a ≤ c/√v ∧ 2*p.barrier.p (c/√v) < v :=
  p.barrier.zero_inputs hβ hT ht ha hH h₀ (p.on_compact ht hswitch)

end Spencer.Legendre.Compact
