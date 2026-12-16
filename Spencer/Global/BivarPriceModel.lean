module

public import Spencer.Global.BivarPricePanel

@[expose] public section

/-! # Polynomial price expressions and their evaluation rules -/
namespace Spencer.Global.Bivar.Price
open Set

/-- A clearing denominator paired with the power coefficients in progress. -/
structure Curve where
  coeff : U
  den : ℕ
  pos : 0 < den

def Curve.form (c : Curve) := Form.input (liftX c.coeff) c.den c.pos
noncomputable def Curve.atU (c : Curve) (u : ℝ) := ueval c.coeff u / c.den
@[simp] theorem Curve.eval (c : Curve) (u z : ℝ) : c.form.val u z = c.atU u := by
  change Bivar.eval (liftX c.coeff) u z / (c.den:ℝ) = _
  rw [eval_liftX]; rfl

structure Model where
  v : Curve
  lg : Curve
  J : Form
  S : Form
  W : Form

structure Bid where
  a : Curve
  b : Curve
  c : Curve
  d : Curve
  e : Curve

noncomputable def Bid.rates (b : Bid) (u : ℝ) : Rates :=
  ⟨b.a.atU u,b.b.atU u,b.c.atU u,b.d.atU u,b.e.atU u⟩

def ratio : Form := Form.input [[200]] 59 (by decide)
@[simp] theorem val_ratio (u z : ℝ) : ratio.val u z = (0.295:ℝ)⁻¹ := by
  change eval [[200]] u z / ((59:ℕ):ℝ) = _
  norm_num [eval,ueval]

def Bid.ell (r : Bid) (x : Form) := r.a.form + r.b.form*x + r.c.form*x*x
def Bid.q (r : Bid) (x : Form) := r.d.form + r.e.form*x
def Bid.mix (r : Bid) (x y : Form) :=
  Form.scalar 2*r.a.form + r.b.form*(x+y) + Form.scalar 2*r.c.form*x*y

@[simp] theorem Bid.val_ell (r : Bid) (x : Form) (u z : ℝ) :
    (r.ell x).val u z = (r.rates u).ell (x.val u z) := by
  simp [ell,rates,Rates.ell]
@[simp] theorem Bid.val_q (r : Bid) (x : Form) (u z : ℝ) :
    (r.q x).val u z = (r.rates u).q (x.val u z) := by
  simp [q,rates,Rates.q]
@[simp] theorem Bid.val_mix (r : Bid) (x y : Form) (u z : ℝ) :
    (r.mix x y).val u z = (r.rates u).mix (x.val u z) (y.val u z) := by
  simp [mix,rates,Rates.mix]

def Model.gapP (m : Model) (x c ℓ q : Form) : Form :=
  m.S + m.v.form*x - c + ℓ*m.J + q*(m.v.form*x*ratio-c)

@[simp] theorem Model.val_gap (m : Model) (x c ℓ q : Form) (u z : ℝ) :
    (m.gapP x c ℓ q).val u z =
      gap (m.v.atU u) (m.S.val u z) (m.J.val u z) (x.val u z) (c.val u z)
        (ℓ.val u z) (q.val u z) := by
  simp [gapP,gap,div_eq_mul_inv]

def Model.test (m : Model) (r : Bid) (x c : Form) : Form := m.gapP x c (r.ell x) (r.q x)
def Model.cross (m : Model) (r : Bid) (x y c d : Form) : Form :=
  Form.scalar 2*m.S + m.v.form*(x+y) - (c+d) + r.mix x y*m.J +
    r.q x*(m.v.form*y*ratio-d) + r.q y*(m.v.form*x*ratio-c)

@[simp] theorem Model.val_test (m : Model) (r : Bid) (x c : Form) (u z : ℝ) :
    (m.test r x c).val u z =
      (r.rates u).test (m.v.atU u) (m.S.val u z) (m.J.val u z) (x.val u z) (c.val u z) := by
  simp [test,Rates.test]
@[simp] theorem Model.val_cross (m : Model) (r : Bid) (x y c d : Form) (u z : ℝ) :
    (m.cross r x y c d).val u z =
      (r.rates u).cross (m.v.atU u) (m.S.val u z) (m.J.val u z) (x.val u z)
      (y.val u z) (c.val u z) (d.val u z) := by
  simp [cross,Rates.cross,div_eq_mul_inv]

structure Region where
  lo : ℤ
  hi : ℤ

noncomputable def cut (a : ℤ) : ℝ := a / 10000
noncomputable def Region.set (v : Region) : Set ℝ := Icc (cut v.lo) (cut v.hi)

def tile (v : Region) (p : Form) (a b : ℤ) :=
  Packed.Circuit.test 2047 v.lo v.hi 10000 a b 10000 p.code

theorem tile_pos {v : Region} {p : Form} {a b : ℤ} (hc : tile v p a b = true)
    {u z : ℝ} (hu : u ∈ v.set) (hz : z ∈ Icc (cut a) (cut b)) : 0 < p.val u z := by
  apply Form.val_pos
  apply Packed.Circuit.test_pos _ _ _ _ _ _ _ _ hc
  · simpa [Region.set,cut] using hu
  · simpa [cut] using hz

def band (v : Region) (p : Form) (b : ℤ) : List ℤ → ℤ → Bool
  | [], a => tile v p a b
  | j::js, a => tile v p a j && band v p b js j

theorem band_pos {v : Region} {p : Form} {a b : ℤ} {js : List ℤ}
    (hc : band v p b js a = true)
    {u z : ℝ} (hu : u ∈ v.set) (hz : z ∈ Icc (cut a) (cut b)) : 0 < p.val u z := by
  induction js generalizing a with
  | nil => exact tile_pos hc hu hz
  | cons j js ih =>
    rw [band,Bool.and_eq_true] at hc
    rcases le_total z (cut j) with h|h
    · exact tile_pos hc.1 hu ⟨hz.1,h⟩
    · exact ih hc.2 ⟨h,hz.2⟩

theorem tile_zero {v : Region} {p : Form} (hc : tile v p 0 1 = true)
    {u : ℝ} (hu : u ∈ v.set) : 0 < p.val u 0 := by
  exact tile_pos hc hu (by norm_num [cut])

noncomputable def Model.good (m : Model) (u t : ℝ) : Prop :=
  ∃ ℓ q : ℝ, 0 ≤ q ∧ 0 < m.v.atU u*ℓ+m.lg.atU u ∧ ∀ z ∈ Icc (0:ℝ) 1,
    let c := if z = 1 then t else min t (m.W.val u z)
    0 < gap (m.v.atU u) (m.S.val u z) (m.J.val u z) t c ℓ q

@[simp] theorem cut_zero : cut 0 = 0 := by norm_num [cut]
@[simp] theorem cut_one : cut 10000 = 1 := by norm_num [cut]

end Spencer.Global.Bivar.Price
