module

public import Spencer.Empirical.WideData
public import Spencer.Global.BivarPriceForm

@[expose] public section

/-! # Price rectangles for a profile with three auxiliary moments -/
namespace Spencer.Empirical.Cubic.Price
open Set Spencer.Global.Bivar

structure Source where
  Lnum : B
  hnum : B
  gnum : B
  jnum : B
  pnum : B
  low : ℤ
  width : ℕ
  scale : ℕ
  den : ℕ
  denv : ℕ
  hw : 0 < width
  hs : 0 < scale
  hd : 0 < den
  hdv : 0 < denv

structure Chart (S : Source) where
  lo : ℝ
  Δ : ℝ
  D : ℝ
  hlo : (S.low:ℝ)/S.scale = lo
  hΔ : (S.width:ℝ)/S.scale = Δ
  hr : (59:ℝ)/200-lo = Δ
  hd : (S.den:ℝ) = D
  hdv : (S.denv:ℝ) = D*Δ

structure Panel where
  a : ℤ
  b : ℤ
  e : ℤ
  f : ℤ
  grid : ℕ
  ℓ₀ : Form
  ℓ₁ : Form
  ℓ₂ : Form
  ℓ₃ : Form
  μ₀ : Form
  μ₁ : Form
  μ₂ : Form
  μ₃ : Form
  ν₀ : Form
  ν₁ : Form
  ν₂ : Form
  ν₃ : Form
  ω₀ : Form
  ω₁ : Form
  ω₂ : Form
  ω₃ : Form
  q₀ : Form
  q₁ : Form

def scope (P : Panel) (u ξ : ℝ) : Prop :=
  u ∈ Icc ((P.a:ℝ)/P.grid) ((P.b:ℝ)/P.grid) ∧
  ξ ∈ Icc ((P.e:ℝ)/P.grid) ((P.f:ℝ)/P.grid)

noncomputable def q (P : Panel) (u f ξ : ℝ) : ℝ :=
  (4 * P.q₀.val u ξ + P.q₁.val u ξ)/5 + (P.q₁.val u ξ - P.q₀.val u ξ)*f

def qgood (P : Panel) : Prop :=
  ∀ u f ξ : ℝ, scope P u ξ → f ∈ Icc (-0.2:ℝ) 0.8 →
  0 ≤ q P u f ξ ∧ q P u f ξ ≤ 4 ∧ (ξ = 1 → 0.22 ≤ q P u f ξ)

namespace Chart
variable {S : Source} (A : Chart S)
noncomputable section

def coord (v : ℝ) : ℝ := (v-A.lo)/A.Δ
def L (v : ℝ) : ℝ := eval S.Lnum (A.coord v) 0 / A.D
def Lp (v : ℝ) : ℝ := eval (dx S.Lnum) (A.coord v) 0 / (A.D*A.Δ)
def h (v z : ℝ) := eval S.hnum (A.coord v) z / A.D
def hv (v z : ℝ) := eval (dx S.hnum) (A.coord v) z / (A.D*A.Δ)
def hz (v z : ℝ) := eval (dz S.hnum) (A.coord v) z / A.D
def hzz (v z : ℝ) := eval (dz (dz S.hnum)) (A.coord v) z / A.D
def g (v z : ℝ) := eval S.gnum (A.coord v) z / A.D
def gv (v z : ℝ) := eval (dx S.gnum) (A.coord v) z / (A.D*A.Δ)
def gz (v z : ℝ) := eval (dz S.gnum) (A.coord v) z / A.D
def gzz (v z : ℝ) := eval (dz (dz S.gnum)) (A.coord v) z / A.D
def j (v z : ℝ) := eval S.jnum (A.coord v) z / A.D
def jv (v z : ℝ) := eval (dx S.jnum) (A.coord v) z / (A.D*A.Δ)
def jz (v z : ℝ) := eval (dz S.jnum) (A.coord v) z / A.D
def jzz (v z : ℝ) := eval (dz (dz S.jnum)) (A.coord v) z / A.D
def p (v z : ℝ) := eval S.pnum (A.coord v) z / A.D
def pv (v z : ℝ) := eval (dx S.pnum) (A.coord v) z / (A.D*A.Δ)
def pz (v z : ℝ) := eval (dz S.pnum) (A.coord v) z / A.D
def pzz (v z : ℝ) := eval (dz (dz S.pnum)) (A.coord v) z / A.D

def curv := Wide.curv A.lo (59/200) A.hz A.hzz A.gz A.gzz A.jz A.jzz A.pz A.pzz
def surplus := Wide.surplus A.lo (59/200) A.L A.Lp
  A.h A.hv A.hz A.g A.gv A.gz A.j A.jv A.jz A.p A.pv A.pz

def good (P : Panel) : Prop :=
  ∀ v f e m ξ : ℝ, scope P (A.coord v) ξ → f ∈ Icc (-0.2:ℝ) 0.8 →
  ∃ ℓ μ ν ω q : ℝ, 0 ≤ q ∧ q ≤ 4 ∧ (ξ = 1 → 0.22 ≤ q) ∧
    ∀ z ∈ Icc (0:ℝ) 1,
      let t := A.curv v f e m ξ
      let W := A.curv v f e m z
      (z ≤ ξ → 0 < A.surplus v f e m z t W ℓ μ ν ω q) ∧
      (ξ ≤ z → 0 < A.surplus v f e m z t t ℓ μ ν ω q)

def prices := Wide.Prices A.lo (59/200) A.L A.Lp
  A.h A.hv A.hz A.hzz A.g A.gv A.gz A.gzz A.j A.jv A.jz A.jzz A.p A.pv A.pz A.pzz

end
end Chart
end Spencer.Empirical.Cubic.Price
