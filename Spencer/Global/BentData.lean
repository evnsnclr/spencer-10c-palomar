module

public import Spencer.Global.Rounding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted rounding with margin-dependent exclusion

The terminal mass uses a single quadratic cost. Exclusion permits a linearly
decreasing surcharge from the first row threshold to the second one.
-/
noncomputable section
open Set
namespace Spencer.Global.Bent

structure Rule where
  r : ℝ
  gamma : ℝ
  delta : ℝ
  a : ℝ
  A : ℝ
  B : ℝ
  D : ℝ
  t₀ : ℝ
  tc : ℝ
  W : ℝ
  alphaLo : ℝ
  L : ℝ
  k : ℝ → ℝ
  V : ℝ → ℝ
  ell : ℝ → ℝ

def z (x : ℝ) := 1-x

namespace Rule
variable (P : Rule)

def R := 1+P.a
def alpha := Real.sqrt (P.gamma/P.a)
def lam := P.A * (P.gamma/P.a)
def mu := P.B * P.alpha
def Q (t : ℝ) := P.A * t^2 - P.B * t - P.D
def penalty (t : ℝ) := P.W * max 0 ((P.tc-t)/(P.tc-P.t₀))
def Qeff (t : ℝ) := P.Q t - P.penalty t
def f (u : ℝ) := P.lam * u^2 - P.mu * u - P.D
def kappa (t : ℝ) := P.alphaLo * (2*P.A*t-P.B)
def decay (t y : ℝ) := Real.exp (-P.kappa t*y - P.lam*y^2)

def p (x : ℝ) := z x * P.ell x
def q (x : ℝ) := 1-P.p x
def wt (x : ℝ) (b : Bool) := if b then 1-z x*P.k x else z x*P.V x
def prob (x : ℝ) (b : Bool) := if b then P.q x else P.p x
def gain (x : ℝ) (b : Bool) :=
  if b then Real.log (P.wt x true / P.q x) else Real.log (P.V x / P.ell x)
def gainMean (x : ℝ) := P.q x * P.gain x true + P.p x * P.gain x false
def d (x : ℝ) := 1+2*x*P.ell x
def mean (x : ℝ) := z x * P.d x
def variance (x : ℝ) := 4*x^2*P.p x*P.q x
def diag (x : ℝ) := (1+x)*(P.r-P.delta*x^2)
def budget (x : ℝ) := (1-x^2)*(P.r-P.delta*x^2)
def factor (t x b : ℝ) :=
  P.wt x true * P.decay t ((1-b)*(1-x)) + P.wt x false * P.decay t ((1+b)*(1+x))
def mass {n : ℕ} (x : Fin n → ℝ) (ε : Fin n → Bool) :=
  Real.exp (-P.f (Round.dist x ε)) * ∏ j, P.wt (x j) (ε j)

end Rule

structure Scalar (P : Rule) : Prop where
  r_pos : 0 < P.r
  r_lt : P.r < 1
  gamma_pos : 0 < P.gamma
  delta_pos : 0 < P.delta
  delta_lt : P.delta < P.r
  a_pos : 0 < P.a
  a_lt : P.a < 1
  R_pos : 0 < P.R
  A_pos : 0 < P.A
  alpha_pos : 0 < P.alpha
  lam_pos : 0 < P.lam
  t₀_pos : 0 < P.t₀
  tc_gt : P.t₀ < P.tc
  W_pos : 0 < P.W
  alphaLo_pos : 0 < P.alphaLo
  alphaLo_le : P.alphaLo ≤ P.alpha
  kappa_pos : 0 < P.kappa P.t₀
  kappa_sq : 2*P.lam ≤ (P.kappa P.t₀)^2
  D_add_L : 0 ≤ P.D + P.L
  a_exp : P.a ≤ Real.exp (-P.L)
  budget_nonneg : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → 0 ≤ P.budget x
  wt_nonneg : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → ∀ b, 0 ≤ P.wt x b
  prob_nonneg : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → ∀ b, 0 ≤ P.prob x b
  prob_sum : ∀ x, (∑ b, P.prob x b) = 1
  wt_lower : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 →
    ∀ b, P.prob x b * Real.exp (P.gain x b) ≤ P.wt x b
  coordinate : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → ∀ S : ℝ,
    P.lam * (2*S*P.mean x - S^2*P.budget x/P.R + P.variance x) -
      P.mu*P.mean x - P.gainMean x ≤ (P.D+P.L)*P.budget x/P.R
  factor_low : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 →
    P.factor P.t₀ x 1 ≤ 1+P.W*P.budget x/P.R ∧
    P.factor P.t₀ x (-1) ≤ 1+P.W*P.budget x/P.R
  factor_high : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 →
    P.factor P.tc x 1 ≤ 1 ∧ P.factor P.tc x (-1) ≤ 1

theorem Rule.Q_scaled (P : Rule) (h : Scalar P) (u : ℝ) : P.Q (P.alpha*u) = P.f u := by
  have hh : P.alpha^2 = P.gamma/P.a := Real.sq_sqrt (div_pos h.gamma_pos h.a_pos).le
  rw [Rule.Q, mul_pow, hh, Rule.f, Rule.lam, Rule.mu]
  ring

def rule320 : Rule where
  r := 0.320
  gamma := 0.23375
  delta := 0.024
  a := 0.65
  A := 0.454
  B := 0.185
  D := 0.177
  t₀ := 1.560
  tc := 2.300
  W := 0.184
  alphaLo := 0.5996794
  L := 0.430
  k x := 0.075 - 0.240*x + 0.280*x^2 - 0.113*x^3
  V x := 0.924 + 0.595*x + 0.022*x^2
  ell x := 0.505 - 0.575*x + 0.180*x^2

end Spencer.Global.Bent
