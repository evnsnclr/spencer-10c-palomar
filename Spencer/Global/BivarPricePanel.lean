module

public import Spencer.Global.BivarPriceForm

@[expose] public section

/-! # Exact price interpolation in the cutoff variable -/
open Set
namespace Spencer.Global.Bivar.Price

noncomputable section

/-- The coefficients of a quadratic and affine price. -/
structure Rates where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def Rates.ell (p : Rates) (x : ℝ) := p.a + p.b*x + p.c*x*x
def Rates.q (p : Rates) (x : ℝ) := p.d + p.e*x
def Rates.mix (p : Rates) (x y : ℝ) := 2*p.a+p.b*(x+y)+2*p.c*x*y

/-- Residual after charging a particular majorant of the truncated curvature. -/
def gap (v S J t cap ℓ q : ℝ) : ℝ :=
  S + v*t - cap + ℓ*J + q*(v*t/0.295-cap)

def Rates.test (p : Rates) (v S J t c : ℝ) : ℝ :=
  gap v S J t c (p.ell t) (p.q t)

def Rates.cross (p : Rates) (v S J x y c d : ℝ) : ℝ :=
    2*S + v*(x+y) - (c+d) + p.mix x y * J +
      p.q x*(v*y/0.295-d) + p.q y*(v*x/0.295-c)

theorem gap_mono (v S J t c d ℓ q : ℝ) (hq : 0 ≤ q) (h : c ≤ d)
    (hp : 0 < gap v S J t d ℓ q) : 0 < gap v S J t c ℓ q := by
  unfold gap at *
  linarith only [h,hp,mul_le_mul_of_nonneg_left h hq]

theorem between {x t y : ℝ} (hx : x ≤ t) (hy : t ≤ y) :
    ∃ u ∈ Icc (0:ℝ) 1, t = (1-u)*x+u*y := by
  rcases (hx.trans hy).eq_or_lt with he|hl
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have h := sub_pos.mpr hl
  refine ⟨(t-x)/(y-x),⟨div_nonneg (sub_nonneg.mpr hx) h.le,
    (div_le_iff₀ h).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

theorem bern_pos (A B C u : ℝ) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hu : u ∈ Icc (0:ℝ) 1) :
    0 < (1-u)^2*A + (1-u)*u*B + u^2*C := by
  have h := sub_nonneg.mpr hu.2
  have h0 := hu.1
  rcases h0.eq_or_lt with h1|h1
  · simpa [← h1]
  · have hx : 0 ≤ (1-u)^2*A + (1-u)*u*B := by positivity
    exact add_pos_of_nonneg_of_pos hx (by positivity)

theorem Rates.multipliers (p : Rates) (v L x t y : ℝ)
    (hx : x ≤ t) (hy : t ≤ y)
    (hq₀ : 0 < p.q x) (hq₁ : 0 < p.q y)
    (h₀ : 0 < v*p.ell x+L) (hm : 0 < v*p.mix x y+2*L) (h₁ : 0 < v*p.ell y+L) :
    0 ≤ p.q t ∧ 0 < v*p.ell t+L := by
  obtain ⟨u,hu,rfl⟩ := between hx hy
  constructor
  · have he : p.q ((1-u)*x+u*y) = (1-u)*p.q x+u*p.q y := by unfold q; ring
    rw [he]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hq₀.le) (mul_nonneg hu.1 hq₁.le)
  · apply lt_of_lt_of_eq (bern_pos _ _ _ _ h₀ hm h₁ hu)
    unfold mix ell
    ring

set_option maxHeartbeats 800000 in
theorem Rates.affine_charge (p : Rates) (v S J x t y : ℝ) (c : ℝ → ℝ)
    (hc : ∀ u, c ((1-u)*x+u*y) = (1-u)*c x + u*c y)
    (hx : x ≤ t) (hy : t ≤ y)
    (h₀ : 0 < p.test v S J x (c x)) (hm : 0 < p.cross v S J x y (c x) (c y))
    (h₁ : 0 < p.test v S J y (c y)) :
    0 < p.test v S J t (c t) := by
  obtain ⟨u,hu,rfl⟩ := between hx hy
  rw [hc]
  apply lt_of_lt_of_eq (bern_pos _ _ _ _ h₀ hm h₁ hu)
  unfold test gap cross ell mix q
  ring

theorem Rates.fixed (p : Rates) (v S J x t y : ℝ) (hx : x ≤ t) (hy : t ≤ y)
    (h₀ : 0 < p.test v S J x x) (hm : 0 < p.cross v S J x y x y)
    (h₁ : 0 < p.test v S J y y) :
    0 < p.test v S J t t :=
  p.affine_charge v S J x t y id (fun _ => rfl) hx hy h₀ hm h₁

theorem Rates.free (p : Rates) (v S J x t y W : ℝ) (hx : x ≤ t) (hy : t ≤ y)
    (h₀ : 0 < p.test v S J x W) (hm : 0 < p.cross v S J x y W W)
    (h₁ : 0 < p.test v S J y W) :
    0 < p.test v S J t W :=
  p.affine_charge v S J x t y (fun _ => W) (fun _ => by ring) hx hy h₀ hm h₁

/-- Only the two adjacent time segments are tested at a crossing.
The kink can lie outside the panel. -/
theorem Rates.kink (p : Rates) (v S J x t y W : ℝ) (hx : x ≤ t) (hy : t ≤ y)
    (h₀ : 0 < p.test v S J x x) (hm : 0 < p.cross v S J x W x W)
    (hW : 0 < p.test v S J W W) (hn : 0 < p.cross v S J W y W W)
    (h₁ : 0 < p.test v S J y W) :
    0 < p.test v S J t (min t W) := by
  rcases le_total t W with h|h
  · rw [min_eq_left h]
    exact p.fixed _ _ _ _ _ _ hx h h₀ hm hW
  · rw [min_eq_right h]
    exact p.free _ _ _ _ _ _ _ h hy hW hn h₁

theorem tail_charge (v S J x t c ℓ q slope : ℝ)
    (hx : x ≤ t) (h₀ : 0 < gap v S J x c ℓ q)
    (h₁ : 0 < v + slope*J + q*(v/0.295)) :
    0 < gap v S J t c (ℓ+slope*(t-x)) q := by
  apply lt_of_lt_of_eq (add_pos_of_pos_of_nonneg h₀ (mul_nonneg (sub_nonneg.mpr hx) h₁.le))
  unfold gap
  ring

theorem tail_fixed (v S J x t ℓ q slope : ℝ)
    (hx : x ≤ t) (h₀ : 0 < gap v S J x x ℓ q)
    (h₁ : 0 < v - 1 + slope*J + q*(v/0.295-1)) :
    0 < gap v S J t t (ℓ+slope*(t-x)) q := by
  apply lt_of_lt_of_eq (add_pos_of_pos_of_nonneg h₀ (mul_nonneg (sub_nonneg.mpr hx) h₁.le))
  unfold gap
  ring

end
end Spencer.Global.Bivar.Price
