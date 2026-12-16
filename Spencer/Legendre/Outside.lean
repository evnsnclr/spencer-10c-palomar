module

public import Spencer.Legendre.Truncate

@[expose] public section

/-!
# Decay, continuity and the one-sided support at the tail join

The strict jump in the chosen derivative gives an upper extension by
the original smooth profile on a neighborhood of the join.
-/
open Set Filter Topology
noncomputable section
namespace Spencer.Legendre
open Spencer.Closing (cutoff)
open Global.R295 (VertexRule)

namespace Base

lemma outside_deriv (m : Base) (b k t : ℝ) :
    HasDerivAt (m.outside b k) (-k*m.outside b k t) t := by
  have h : HasDerivAt (fun u : ℝ => -k * (u-b)) (-k) t := by
    simpa using (((hasDerivAt_id' t).sub_const b).const_mul (-k))
  unfold outside
  convert h.exp.const_mul (m.p b) using 1
  all_goals first | rfl | ring

lemma outside_second (m : Base) (b k t : ℝ) :
    HasDerivAt (fun u => -k * m.outside b k u) (k^2*m.outside b k t) t := by
  convert (m.outside_deriv b k t).const_mul (-k) using 1
  all_goals first | rfl | ring

lemma outside_cont (m : Base) (b k : ℝ) : Continuous (m.outside b k) :=
  continuous_iff_continuousAt.mpr fun t => (m.outside_deriv b k t).continuousAt

lemma extendY (m : Base) {b l k : ℝ} (e : ℝ) {t : ℝ} (ht : t ≤ b) :
    (m.extend b l k).Y e t = (m.truncate l).Y e t := by
  simp only [Y,YF,extend,truncate,if_pos ht]

lemma Y_above (m : Base) {b l k : ℝ} (e : ℝ) {t : ℝ} (ht : b < t) (hl : l < t) :
    (m.extend b l k).Y e t = m.outside b k t * (1-e^2/2) := by
  simp only [Y,YF,extend,truncate,cutoff,if_neg (not_le.mpr ht),if_neg (not_le.mpr hl)]
  ring

end Base

namespace Compact
variable {m : Base} {a b l k E : ℝ} {rule : VertexRule} (c : Compact m a b l k E rule)
include c

lemma outside_pos (t : ℝ) : 0 < m.outside b k t :=
  mul_pos (c.p_pos b ⟨c.a_b.le,le_rfl⟩) (Real.exp_pos _)

lemma positive (t : ℝ) (ht : a ≤ t) : 0 < (m.extend b l k).p t := by
  by_cases h : t ≤ b
  · rw [m.extend_p h]; exact c.p_pos _ ⟨ht,h⟩
  · simpa only [Base.extend,if_neg h] using c.outside_pos t

lemma p_cont : Continuous m.p :=
  continuous_iff_continuousAt.mpr fun t => (c.dp t).continuousAt

lemma continuous_p : Continuous (m.extend b l k).p :=
  Continuous.if_le c.p_cont (m.outside_cont b k) continuous_id continuous_const
    (fun t (h : t = b) => h ▸ (m.outside_at b k).symm)

lemma continuous_u : Continuous (m.extend b l k).u :=
  continuous_iff_continuousAt.mpr fun t => (c.du_cut t).continuousAt

lemma continuous_h : Continuous (m.extend b l k).h :=
  continuous_iff_continuousAt.mpr fun t => (c.dh_cut t).continuousAt

lemma continuous_j : Continuous (m.extend b l k).j :=
  continuous_iff_continuousAt.mpr fun t => (c.dj_cut t).continuousAt

lemma antitone : AntitoneOn (m.extend b l k).p (Ici a) := by
  have h₁ : AntitoneOn m.p (Icc a b) := by
    refine (strictAntiOn_of_deriv_neg (convex_Icc a b) c.p_cont.continuousOn ?_).antitoneOn
    intro t ht
    rw [(c.dp t).deriv]
    exact c.dp_neg t (interior_subset ht)
  have h₂ : Antitone (m.outside b k) := by
    intro t u htu
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub_right htu b) (neg_nonpos.mpr c.k_pos.le)))
      (c.p_pos b ⟨c.a_b.le,le_rfl⟩).le
  intro x hx y hy h
  by_cases hb : y ≤ b
  · rw [m.extend_p hb,m.extend_p (h.trans hb)]
    exact h₁ ⟨hx,h.trans hb⟩ ⟨hy,hb⟩ h
  have h₃ : (m.extend b l k).p y = m.outside b k y := if_neg hb
  rw [h₃]
  by_cases hb' : x ≤ b
  · rw [m.extend_p hb']
    exact (h₂ (le_of_not_ge hb)).trans ((m.outside_at b k).le.trans
      (h₁ ⟨hx,hb'⟩ ⟨c.a_b.le,le_rfl⟩ hb'))
  · simpa only [Base.extend,if_neg hb'] using h₂ h

open SignType in
lemma join_above : ∀ᶠ t in 𝓝 b, (m.extend b l k).p t ≤ m.p t := by
  have hd : deriv (fun t => m.p t - m.outside b k t) b > 0 := by
    rw [((c.dp b).fun_sub (m.outside_deriv b k b)).deriv, m.outside_at]
    exact sub_pos.mpr c.join
  have hz : m.p b - m.outside b k b = 0 := by rw [m.outside_at,sub_self]
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz] with t ht
  by_cases h : t ≤ b
  · exact (m.extend_p h).le
  have hs : sign (m.p t - m.outside b k t) = 1 :=
    ht.trans (sign_pos (sub_pos.mpr (not_le.mp h)))
  simpa only [Base.extend,if_neg h] using (sub_pos.mp (sign_eq_one_iff.mp hs)).le

lemma upper_support (x : ℝ) : ∃ f f' : ℝ → ℝ,
    f x = (m.extend b l k).p x ∧ f' x = (m.extend b l k).dp x ∧
    (∀ᶠ t in 𝓝 x, (m.extend b l k).p t ≤ f t) ∧
    (∀ t, HasDerivAt f (f' t) t) ∧ HasDerivAt f' ((m.extend b l k).ddp x) x := by
  by_cases h : x ≤ b
  · refine ⟨m.p,m.dp,(m.extend_p h).symm,(if_pos h).symm,?_,c.dp,?_⟩
    · rcases h.eq_or_lt with rfl | hl
      · exact c.join_above
      · filter_upwards [gt_mem_nhds hl] with t ht
        exact (m.extend_p (le_of_lt ht)).le
    · simpa only [Base.extend,if_pos h] using c.ddp x
  · refine ⟨m.outside b k,fun t => -k*m.outside b k t,(if_neg h).symm,
      (if_neg h).symm,?_,m.outside_deriv b k,?_⟩
    · filter_upwards [lt_mem_nhds (not_le.mp h)] with t ht
      simp only [Base.extend,if_neg (not_le.mpr ht),le_refl]
    · simpa only [Base.extend,if_neg h] using m.outside_second b k x

end Compact
end Spencer.Legendre
