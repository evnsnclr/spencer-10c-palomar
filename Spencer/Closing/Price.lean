module

public import Spencer.Closing.Quadratic

@[expose] public section

/-! # Prices from the two constant pieces and the finite interpolation intervals -/

namespace Spencer.Closing
open Set Check Global.Bivar

def Region.good (r : Region) (c : Rates ℝ) : Prop :=
  match r with
  | .middle => 0 < c.f
  | .low | .high => c.f = 0 ∧ c.g = 0

def Region.ready (r : Region) (c : Rates ℝ) (δ : ℝ) : Prop :=
  r.inside c δ ∧ r.good c ∧ c.eta δ ∈ Icc (0:ℝ) 1

namespace Signs

private lemma affine_lower {a l x y : ℝ} (ha : 0 < a)
    (hv : 0 < a+(l-1)*y) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ≤ a + l*x := by
  rcases le_total 1 l with h|h
  · linarith only [ha,mul_le_mul_of_nonneg_right h hx]
  · linarith only [hv,mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr h)]

private lemma affine_upper {a l x y v : ℝ} (hl : 0 ≤ l)
    (hv : 0 < a+(l-1)*v) (hy : 0 < a+(l-1)*y) (hx : v ≤ x) :
    min x y ≤ a + l*x := by
  rcases le_total y x with h|h
  · exact (min_le_right _ _).trans (by linarith only [hy,mul_le_mul_of_nonneg_left h hl])
  · refine (min_le_left _ _).trans ?_
    rcases le_total 1 l with h1|h1
    · linarith only [hv,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h1)]
    · linarith only [hy,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1)]

private lemma common {p : Values Form} {c : Rates Form} {x z δ : ℝ}
    (hp : 0 < (p.val x z).Y)
    (hg : (c.val x z).f = 0 ∧ (c.val x z).g = 0)
    (he : (c.val x z).eta δ ∈ Icc (0:ℝ) 1) :
    0 ≤ (L p c).val x z ∧
    (p.val x z).pay (c.val x z) δ = (A p c).val x z + (L p c).val x z * δ := by
  simp only [Rates.val] at hg
  obtain ⟨hf,hm⟩ := hg
  simp only [Rates.eta,Rates.val,hf,zero_mul,add_zero] at he
  constructor
  · simp only [L,Form.val_mul,Form.val_add,one,Form.val_scalar,Int.cast_one,val_D]
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg d_pos.le he.1)) hp.le
  · simp [Values.pay,Values.val,Rates.val,Rates.eta,Rates.mu,hf,hm,A,L,one]
    ring

lemma low_pos {role : Role} {p : Values Form} {c : Rates Form} {x z δ : ℝ}
    (hp : 0 < (p.val x z).Y)
    (hr : Region.low.ready (c.val x z) δ)
    (hc : holds (lo p c role) x z) :
    role.target δ (p.val x z).W ≤ (p.val x z).pay (c.val x z) δ := by
  obtain ⟨hl,he⟩ := common hp hr.2.1 hr.2.2
  have hδ : 0 < δ ∧ δ ≤ c.u.val x z := hr.1
  rw [he]
  cases role with
  | fixed =>
    simp [lo,holds,one] at hc
    exact affine_lower hc.1 hc.2 hδ.1.le hδ.2
  | tail =>
    simp [lo,holds] at hc
    change p.W.val x z ≤ _
    linarith only [hc,mul_nonneg hl hδ.1.le]
  | regular =>
    simp [lo,holds,one] at hc
    change min δ (p.W.val x z) ≤ _
    rcases hc with ⟨ha,hv⟩|⟨ha,hw'⟩
    · exact (min_le_left _ _).trans (affine_lower ha hv hδ.1.le hδ.2)
    · rcases le_total (p.W.val x z) 0 with hw|hw
      · exact (min_le_right _ _).trans (hw.trans (add_nonneg ha.le (mul_nonneg hl hδ.1.le)))
      let y := min δ (p.W.val x z)
      have hy : 0 ≤ y := le_min hδ.1.le hw
      have hw₀ : y ≤ p.W.val x z := min_le_right _ _
      exact (affine_lower ha hw' hy hw₀).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hl))

lemma high_pos {role : Role} {p : Values Form} {c : Rates Form} {x z δ : ℝ}
    (hp : 0 < (p.val x z).Y) (hr : Region.high.ready (c.val x z) δ)
    (hc : holds (hi p c role) x z) :
    role.target δ (p.val x z).W ≤ (p.val x z).pay (c.val x z) δ := by
  obtain ⟨hl,he⟩ := common hp hr.2.1 hr.2.2
  have hδ : c.v.val x z ≤ δ := hr.1
  rw [he]
  cases role with
  | fixed =>
    simp [hi,holds,one] at hc
    change δ ≤ _
    linarith only [hc.1,mul_le_mul_of_nonneg_left hδ (sub_nonneg.mpr hc.2.le)]
  | tail =>
    simp [hi,holds] at hc
    change p.W.val x z ≤ _
    linarith only [hc,mul_le_mul_of_nonneg_left hδ hl]
  | regular =>
    simp [hi,holds,one] at hc
    change min δ (p.W.val x z) ≤ _
    rcases hc with ⟨hv,hw⟩|hw
    · exact affine_upper hl hv hw hδ
    · exact (min_le_right _ _).trans (by linarith only [hw,mul_le_mul_of_nonneg_left hδ hl])

theorem sound {role : Role} {p : Values Form} {c : Rates Form} {x z δ : ℝ}
    {r : Region} (hp : 0 < (p.val x z).Y) (hr : r.ready (c.val x z) δ)
    (hc : holds (claim p c role r) x z) :
    role.target δ (p.val x z).W ≤ (p.val x z).pay (c.val x z) δ := by
  cases r with
  | low => exact low_pos hp hr hc
  | high => exact high_pos hp hr hc
  | middle => exact mid_pos hp hr.2.1 hr.1 hc

end Signs
end Spencer.Closing

namespace Spencer.Closing.Signs
open Set Check Global.Bivar

theorem rank_sound {W R H : Form} {c : Rates Form} {r : Region} {x z δ : ℝ}
    (hH : 0 ≤ H.val x z) (hW : W.val x z ≤ δ)
    (hr : r.ready (c.val x z) δ) (hc : holds (rank W R H c r) x z) :
    R.val x z ≤ d*(c.val x z).eta δ*H.val x z := by
  cases r with
  | low =>
    have hδ : 0 < δ ∧ δ ≤ c.u.val x z := hr.1
    simp [rank,holds] at hc
    exact ((not_lt.mpr (hW.trans hδ.2)) hc).elim
  | high =>
    have hf : c.f.val x z = 0 := hr.2.1.1
    simp [rank,holds] at hc
    simpa [Rates.eta,Rates.val,hf] using hc.le
  | middle =>
    have hδ : δ ∈ Icc (c.u.val x z) (c.v.val x z) := hr.1
    have hf : 0 < c.f.val x z := hr.2.1
    simp [rank,holds] at hc
    have aux (w : ℝ) (hw : w ≤ δ)
        (h : R.val x z < d*(c.a.val x z+c.f.val x z*w)*H.val x z) :
        R.val x z ≤ d*(c.val x z).eta δ*H.val x z :=
      h.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hf.le)) d_pos.le) hH)
    rcases hc with h|h|h
    · exact ((not_lt.mpr (hW.trans hδ.2)) h).elim
    · exact aux _ hδ.1 h
    · exact aux _ hW h

end Spencer.Closing.Signs
