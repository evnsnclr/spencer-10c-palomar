module

public import Spencer.Legendre.P15Box

@[expose] public section

/-! # Clearing the denominator in the charge for the terminal row moment -/

namespace Spencer.Legendre.P15
open Spencer.Closing hiding Base Barrier center d
open Set Check Global.Bivar

structure Chosen (r : Region) (c : Rates Form) (z δ : ℝ) : Prop where
  uniform : ∀ x, c.val x z = c.val 0 z
  ready : r.ready (c.val 0 z) δ

lemma Chosen.on {r c z δ} (h : Chosen r c z δ) (x : ℝ) :
    r.ready (c.val x z) δ := by rw [h.uniform]; exact h.ready

private lemma centered {e η w y r s : ℝ} (he : 0 < 1-e^2/2)
    (h : (r*(1-e^2/2)+e*s)^2 ≤
      d*η*((r*(1-e^2/2)+e*s)^2+(1-e^2/2)*(1-e^2/2)*w*y)) :
    (1-d*η)*(r-center e*s)^2 ≤ d*η*w*y := by
  have hf : (r-center e*s)*(1-e^2/2) = r*(1-e^2/2)+e*s := by
    unfold center
    have hpos : 0 < 2-e^2 := by linarith only [he]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (pow_pos he 2)
  rw [mul_assoc,← mul_pow,hf]
  linarith only [h]

variable {r : Region} {c : Rates Form} {t e δ : ℝ}

lemma Verified.rank (v : Verified r c) (s : Shape)
    (h : Chosen r c (ez e) δ) (he : e ∈ Icc (-E) E) (ht : t ∈ Icc a b)
    (hw : (raw.truncate l).ddY e t ≤ δ) :
    let η := (c.val 0 (ez e)).eta δ
    (1-d*η)*((raw.truncate l).dB e t-center e*(raw.truncate l).dY e t)^2 ≤
      d*η*(raw.truncate l).ddY e t*(raw.truncate l).J t := by
  let m := raw.truncate l
  have hp : 0 < m.J t := charge_pos ht
  have hW : 0 < m.ddY e t := (s.bounds he ht).2
  have hb := base_pos he
  dsimp only
  rcases le_or_gt t l with hu|hu
  · let x := pc t
    let z := ez e
    have h₁ : left.J.val x z = m.J t := left_J t e hu
    have h₂ : left.Y''.val x z = m.ddY e t :=
      congrArg Values.W (left_val t e hu)
    have h₃ : left.R.val x z = (m.dB e t * (1-e^2/2) + e*m.dY e t)^2 := by
      simp only [Inputs.R,Form.val_mul,Form.val_add,z,x,base_val,ev_val,left_dB t e hu,
        left_dY t e hu,pow_two,m]
    have h₄ : left.H.val x z =
        left.R.val x z + (1-e^2/2)*(1-e^2/2)*m.ddY e t*m.J t := by
      have hb₀ : base.val x z = 1-e^2/2 := base_val _ _
      rw [Inputs.H,Form.val_add,Form.val_mul,Form.val_mul,Form.val_mul,hb₀,h₁,h₂]
    have h₀ : 0 ≤ left.H.val x z := by
      rw [h₄,h₃]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg
        (mul_nonneg hb.le hb.le) hW.le) hp.le)
    have hc := v.rank_ok (bounds_left he ⟨ht.1,hu⟩)
    have h₅ : left.vals.W.val x z ≤ δ := h₂.le.trans hw
    have h₆ := Signs.rank_sound h₀ h₅ (h.on x) hc
    rw [h.uniform,h₄,h₃] at h₆
    exact centered hb h₆
  · have hid : (raw.truncate l).dB e t-center e*(raw.truncate l).dY e t = 0 := by
      simp only [Legendre.Base.dB,Legendre.Base.dY,Legendre.Base.truncate,cutoff,if_neg (not_le.mpr hu),center,
        sub_zero,zero_sub,mul_zero,add_zero]
      have hpos : 0 < 2-e^2 := by linarith only [hb]
      field_simp
      ring
    rw [hid,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg Signs.d_pos.le h.ready.2.2.1) hW.le) hp.le

end Spencer.Legendre.P15
