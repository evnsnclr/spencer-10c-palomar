module

public import Spencer.Legendre.Mass
public import Spencer.Global.Jet

@[expose] public section

/-!
# The zero-row entrance to the homogeneous terminal phase

At any fixed center the product t²Y_e(t) decreases. Taking the center
of the lower resource point after this comparison avoids a separate
drift assumption on the entrance envelope.
-/
open Filter Set Topology
noncomputable section
namespace Spencer.Legendre.Barrier
open Global (Jet)

variable (m : Barrier)

lemma Y_le {t : ℝ} (ht : m.a ≤ t) (e : ℝ) : m.toBase.Y e t ≤ m.p t := by
  have hl := m.dual t ht
  have hx := m.J_pos t ht
  have hs := sq_nonneg (m.h t - e * m.toBase.J t)
  apply (mul_le_mul_iff_left₀ hx).mp
  unfold Base.Y Base.YF
  unfold Base.J at *
  linarith only [hl,hs]

variable {e : ℝ} (he : e ∈ Icc (-m.E) m.E)
include he
open SignType in
private lemma improve_right {t y : ℝ} (ht : m.a ≤ t) (hy : t < y) :
    ∃ u ∈ Icc t y, m.toBase.Y e u*u^2 < m.toBase.Y e t*t^2 := by
  have ht₀ := m.a_pos.trans_le ht
  have hj := Jet.affine t 1
  obtain ⟨g₀,hg₀,hg,_,hjet,_⟩ := m.support _ _ _ hj e
  simp only [add_zero,mul_one] at hg₀ hg hjet
  let f := fun x => m.toBase.YF e (t+x) (g₀ x)
  have hf : f 0 = m.toBase.Y e t := by simp [f,hg₀,Base.Y]
  have ha : ∀ᶠ x in 𝓝 0, m.toBase.Y e (t+x) ≤ f x := by
    have h₁ : 0 < 1 - e := by linarith [m.E_small,he.2]
    have h₂ : 0 < 1 + e := by linarith [m.E_small,he.1]
    have h₃ : 0 < 1 - e^2/2 := by linarith only [mul_pos h₁ h₂]
    filter_upwards [hg] with x hx
    unfold f Base.Y Base.YF
    linarith only [mul_nonneg (sub_nonneg.mpr hx) h₃.le]
  have hp : HasDerivAt f (m.toBase.dY e t) 0 := hjet.first
  let g := fun x => f x*(t+x)^2 - m.toBase.Y e t*t^2
  have hd : deriv g 0 < 0 := by
    have hu := ((hasDerivAt_id' (0:ℝ)).const_add t).pow 2
    have hg := (hp.fun_mul hu).sub_const (m.toBase.Y e t*t^2)
    rw [show deriv g 0 = _ from hg.deriv]
    simp only [hf,Pi.pow_apply,add_zero,mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    have hs := m.S_pos e he t ht
    unfold Base.S at hs
    linarith only [mul_pos ht₀ hs]
  have hg : g 0 = 0 := by simp [g,hf]
  have hp' := eventually_nhdsWithin_sign_eq_of_deriv_neg hd hg
  have hr : ∀ᶠ x in 𝓝[>] (0:ℝ), x < y - t :=
    (gt_mem_nhds (sub_pos.mpr hy) : ∀ᶠ x in 𝓝 (0:ℝ), x < y-t).filter_mono nhdsWithin_le_nhds
  have hr₀ : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',hs,hl⟩ := (hr.and (hr₀.and
    ((hp'.filter_mono nhdsWithin_le_nhds).and (ha.filter_mono nhdsWithin_le_nhds)))).exists
  change 0 < x at hx'
  have hh := sign_eq_neg_one_iff.mp (hs.trans (sign_neg (sub_neg.mpr hx')))
  exact ⟨t+x,⟨by linarith,by linarith⟩,(mul_le_mul_of_nonneg_right hl
    (sq_nonneg _)).trans_lt (sub_neg.mp hh)⟩

theorem radial_anti : AntitoneOn (fun t => m.toBase.Y e t*t^2) (Ici m.a) := by
  intro x hx y _ hxy
  let g := fun t => m.toBase.Y e t*t^2
  have hc : Continuous g := by
    have hY : Continuous (m.toBase.Y e) :=
      (((m.p_cont.sub m.u_cont).add (continuous_const.mul m.h_cont))).sub
        ((continuous_const.mul (m.p_cont.add m.j_cont)).div_const 2)
    exact hY.mul (continuous_id.pow 2)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy) hc.continuousOn
  have hxz : g z ≤ g x := hm (left_mem_Icc.mpr hxy)
  rcases hz.2.eq_or_lt with he|hl
  · exact he ▸ hxz
  · obtain ⟨u,hu,hlt⟩ := m.improve_right he (le_trans hx hz.1) hl
    exact False.elim (hlt.not_ge (hm (show u ∈ Icc x y from ⟨hz.1.trans hu.1,hu.2⟩)))


lemma entrance_bound {c v w : ℝ} (hv : 0 < v) (hw : v ≤ w)
    (hd : m.a ≤ c/√w) (hp : 2*m.p (c/√w) < w) :
    m.a ≤ c/√v ∧ 2*m.toBase.Y e (c/√v) < v := by
  have hw' := hv.trans_le hw
  have hc : 0 < c := by simpa using (lt_div_iff₀ (Real.sqrt_pos.mpr hw')).mp (m.a_pos.trans_le hd)
  have hl : c/√w ≤ c/√v :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hv) (Real.sqrt_le_sqrt hw)
  refine ⟨hd.trans hl,?_⟩
  have he := m.radial_anti he hd (hd.trans hl) hl
  dsimp only at he
  rw [div_pow,div_pow,Real.sq_sqrt hv.le,Real.sq_sqrt hw'.le] at he
  have hh : m.toBase.Y e (c/√v) * w ≤ m.toBase.Y e (c/√w) * v := by
    field_simp at he
    simpa only [mul_comm v] using he
  apply lt_of_mul_lt_mul_right _ hw'.le
  linarith only [hh,mul_lt_mul_of_pos_right hp hv,mul_le_mul_of_nonneg_right (m.Y_le hd e) hv.le]

omit he in
theorem zero_entrance {n : ℕ} (hn : 0 < n) {c v w : ℝ} (hv : 0 < v) (hw : v ≤ w)
    (hd : m.a ≤ c/√w) (hp : 2*m.p (c/√w) < w) :
    m.a ≤ c/√v ∧ m.cost v (fun _ : Bool × Fin n => c) < n := by
  have : NeZero n := ⟨hn.ne'⟩
  have h₁ := (m.entrance_bound ⟨neg_nonpos.mpr m.E_pos.le,m.E_pos.le⟩ hv hw hd hp).1
  have hc := m.avg_mem (t := fun _ : Bool × Fin n => c / √v) (fun _ => h₁)
  have h₂ := (m.entrance_bound hc hv hw hd hp).2
  refine ⟨h₁,?_⟩
  rw [cost,div_lt_iff₀ hv]
  simp only [score,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_lt_mul_of_pos_left h₂ (by positivity)

end Spencer.Legendre.Barrier
