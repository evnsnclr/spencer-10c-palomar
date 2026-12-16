module

public import Spencer.Empirical.CubicReduce
public import Spencer.Empirical.CubicControls

@[expose] public section

/-! # The ten quadratic coefficient streams for the surplus -/
namespace Spencer.Empirical.Cubic.Price
open Spencer.Global.Bivar Spencer.Empirical.Trivariate

variable (S : Source)

def v₀ := Scaled.input .plain [[S.low],[S.width]] S.scale S.hs
def u₀ := Scaled.input .plain [[0],[1]] 1 (by decide)
def z₀ (M : Mode) := Scaled.input M [[0,1]] 1 (by decide)
def l₀ := Scaled.input .plain (trimB (zzero S.Lnum)) S.den S.hd
def lp₀ := Scaled.input .plain (trimB (zzero (dx S.Lnum))) S.denv S.hdv
def half := Scaled.input .plain [[1]] 2 (by decide)
def fifth := Scaled.input .plain [[1]] 5 (by decide)
def rinv := Scaled.input .plain [[200]] 59 (by decide)
def slope := Scaled.input .plain [[S.scale]] (2*S.width) (Nat.mul_pos (by decide) S.hw)

def h₀ (M : Mode) := Scaled.input M (trimB S.hnum) S.den S.hd
def hv₀ (M : Mode) := Scaled.input M (trimB (dx S.hnum)) S.denv S.hdv
def hz₀ (M : Mode) := Scaled.input M (trimB (dz S.hnum)) S.den S.hd
def hzz₀ (M : Mode) := Scaled.input M (trimB (dz (dz S.hnum))) S.den S.hd
def wh (M : Mode) := hz₀ S M + Scaled.scalar 2 * z₀ M * hzz₀ S M
def sh (M : Mode) := l₀ S * hv₀ S M - lp₀ S * z₀ M * hz₀ S M

def g₀ (M : Mode) := Scaled.input M (trimB S.gnum) S.den S.hd
def gv₀ (M : Mode) := Scaled.input M (trimB (dx S.gnum)) S.denv S.hdv
def gz₀ (M : Mode) := Scaled.input M (trimB (dz S.gnum)) S.den S.hd
def gzz₀ (M : Mode) := Scaled.input M (trimB (dz (dz S.gnum))) S.den S.hd
def wg (M : Mode) := gz₀ S M + Scaled.scalar 2 * z₀ M * gzz₀ S M
def sg (M : Mode) := l₀ S * gv₀ S M - lp₀ S * z₀ M * gz₀ S M

def j₀ (M : Mode) := Scaled.input M (trimB S.jnum) S.den S.hd
def jv₀ (M : Mode) := Scaled.input M (trimB (dx S.jnum)) S.denv S.hdv
def jz₀ (M : Mode) := Scaled.input M (trimB (dz S.jnum)) S.den S.hd
def jzz₀ (M : Mode) := Scaled.input M (trimB (dz (dz S.jnum))) S.den S.hd
def wj (M : Mode) := jz₀ S M + Scaled.scalar 2 * z₀ M * jzz₀ S M
def sj (M : Mode) := l₀ S * jv₀ S M - lp₀ S * z₀ M * jz₀ S M

def p₀ (M : Mode) := Scaled.input M (trimB S.pnum) S.den S.hd
def pv₀ (M : Mode) := Scaled.input M (trimB (dx S.pnum)) S.denv S.hdv
def pz₀ (M : Mode) := Scaled.input M (trimB (dz S.pnum)) S.den S.hd
def pzz₀ (M : Mode) := Scaled.input M (trimB (dz (dz S.pnum))) S.den S.hd
def wp (M : Mode) := pz₀ S M + Scaled.scalar 2 * z₀ M * pzz₀ S M
def sp (M : Mode) := l₀ S * pv₀ S M - lp₀ S * z₀ M * pz₀ S M

def F (N : Mode) := v₀ S * wh S .plain * rinv - wh S N
def G (N : Mode) := u₀ * (v₀ S * wg S .plain * rinv - wg S N)
def J (N : Mode) := u₀ * (v₀ S * wj S .plain * rinv - wj S N)
def K (N : Mode) := u₀ * (v₀ S * wp S .plain * rinv - wp S N)
def q0 (P : Panel) := (Scaled.scalar 4 * Scaled.lift P.q₀ + Scaled.lift P.q₁)*fifth
def q1 (P : Panel) := Scaled.lift P.q₁ - Scaled.lift P.q₀

def R0 (P : Panel) (M N : Mode) :=
  sh S M - l₀ S + v₀ S * wh S .plain - wh S N +
    Scaled.lift P.ℓ₀ * (h₀ S M - v₀ S) + Scaled.lift P.μ₀ * g₀ S M +
    Scaled.lift P.ν₀ * j₀ S M + Scaled.lift P.ω₀ * p₀ S M +
    q0 P * F S N

def R1 (P : Panel) (M N : Mode) :=
  u₀ * (sg S M + v₀ S * wg S .plain - wg S N) +
    Scaled.lift P.ℓ₁ * (h₀ S M - v₀ S) + Scaled.lift P.μ₁ * g₀ S M +
    Scaled.lift P.ν₁ * j₀ S M + Scaled.lift P.ω₁ * p₀ S M - Scaled.lift P.μ₀ +
    q1 P * F S N + q0 P * G S N

def R2 (P : Panel) (M N : Mode) :=
  u₀ * (sj S M + v₀ S * wj S .plain - wj S N) +
    Scaled.lift P.ℓ₂ * (h₀ S M - v₀ S) + Scaled.lift P.μ₂ * g₀ S M +
    Scaled.lift P.ν₂ * j₀ S M + Scaled.lift P.ω₂ * p₀ S M - Scaled.lift P.ν₀ +
    q0 P * J S N

def R3 (P : Panel) (M N : Mode) :=
  u₀ * (sp S M + v₀ S * wp S .plain - wp S N) +
    Scaled.lift P.ℓ₃ * (h₀ S M - v₀ S) + Scaled.lift P.μ₃ * g₀ S M +
    Scaled.lift P.ν₃ * j₀ S M + Scaled.lift P.ω₃ * p₀ S M - Scaled.lift P.ω₀ +
    q0 P * K S N

def R4 (P : Panel) (M N : Mode) :=
  l₀ S * slope S + u₀ * Scaled.lift P.ℓ₀ * half +
    u₀ * Scaled.lift P.ℓ₁ * g₀ S M * half -
    Scaled.lift P.μ₁ + q1 P * G S N

def R5 (P : Panel) (M N : Mode) :=
  u₀ * Scaled.lift P.ℓ₂ * g₀ S M * half +
    u₀ * Scaled.lift P.ℓ₁ * j₀ S M * half -
    Scaled.lift P.μ₂ - Scaled.lift P.ν₁ + q1 P * J S N

def R6 (P : Panel) (M N : Mode) :=
  u₀ * Scaled.lift P.ℓ₃ * g₀ S M * half +
    u₀ * Scaled.lift P.ℓ₁ * p₀ S M * half -
    Scaled.lift P.μ₃ - Scaled.lift P.ω₁ + q1 P * K S N

def R7 (P : Panel) (M : Mode) :=
  l₀ S * slope S + u₀ * Scaled.lift P.ℓ₀ * half +
    u₀ * Scaled.lift P.ℓ₂ * j₀ S M * half -
    Scaled.lift P.ν₂

def R8 (P : Panel) (M : Mode) :=
  u₀ * Scaled.lift P.ℓ₃ * j₀ S M * half +
    u₀ * Scaled.lift P.ℓ₂ * p₀ S M * half -
    Scaled.lift P.ν₃ - Scaled.lift P.ω₂

def R9 (P : Panel) (M : Mode) :=
  l₀ S * slope S + u₀ * Scaled.lift P.ℓ₀ * half +
    u₀ * Scaled.lift P.ℓ₃ * p₀ S M * half -
    Scaled.lift P.ω₃

def coeff (P : Panel) (M N : Mode) : Coeff :=
  ⟨R0 S P M N, R1 S P M N, R2 S P M N, R3 S P M N,
   R4 S P M N, R5 S P M N, R6 S P M N, R7 S P M, R8 S P M, R9 S P M⟩

def rect (P : Panel) (i k : ℕ) : Trivariate.Box :=
  let d := factor P.a P.b P.grid
  let g := factor P.e P.f P.grid
  ⟨P.a/d,P.b/d,(P.grid:ℤ)/d,P.e/g,P.f/g,(P.grid:ℤ)/g,i,i+1,k⟩

def check (P : Panel) (bits n m k : ℕ) (M N : Mode) (pieces i : ℕ) : Bool :=
  Cubic.quick bits n m k (rect P i pieces) (coeff S P M N).controls

def checked (P : Panel) (bits n m k : ℕ) (M N : Mode) (pieces : ℕ) : Bool :=
  (List.range pieces).all (check S P bits n m k M N pieces)

end Spencer.Empirical.Cubic.Price
