module

public import Spencer.Global.R295.RankMarginData
public import Spencer.Global.Core

@[expose] public section

/-! # Scalar data for the terminal phase with one homogeneous row moment -/

open Filter Topology Set
noncomputable section
namespace Spencer.Closing

structure Base where
  p : ℝ → ℝ
  dp : ℝ → ℝ
  ddp : ℝ → ℝ
  q : ℝ → ℝ
  dq : ℝ → ℝ
  ddq : ℝ → ℝ

def d : ℝ := 1 / 0.295 - 1
def center (e : ℝ) : ℝ := -e / (1 - e^2/2)

namespace Base
variable (m : Base)

def Y (e t : ℝ) : ℝ := m.p t * (1 - (m.q t - e)^2/2)
def dY (e t : ℝ) : ℝ :=
  m.dp t * (1 - (m.q t - e)^2/2) - m.p t * (m.q t - e) * m.dq t
def ddY (e t : ℝ) : ℝ :=
  m.ddp t * (1 - (m.q t - e)^2/2) - 2*m.dp t * (m.q t - e) * m.dq t -
    m.p t * (m.dq t ^ 2 + (m.q t - e) * m.ddq t)

def B (e t : ℝ) : ℝ := m.p t * (m.q t - e)
def dB (e t : ℝ) : ℝ := m.dp t * (m.q t - e) + m.p t * m.dq t
def S (e t : ℝ) : ℝ := -t * m.dY e t - 2 * m.Y e t
def T (a e δ t : ℝ) : ℝ := if t = a then δ else min δ (m.ddY e t)

def priced (a e δ η μ t : ℝ) : Prop :=
  m.T a e δ t ≤ (1-η)*m.S e t + (1+d*η)*δ*m.Y e t + μ*m.B e t ∧
  (m.ddY e t ≤ δ →
    (1-d*η)*(m.dB e t-center e*m.dY e t)^2 ≤ d*η*m.ddY e t*m.Y e t)

def priceBounds (a b k E : ℝ) : Prop :=
  ∀ e ∈ Icc (-E) E, ∀ δ : ℝ, 0 < δ → ∃ η ∈ Icc (0:ℝ) 1, ∃ μ : ℝ,
    k^2*(1-e^2/2) ≤ (1-η)*(k*b-2)*(1-e^2/2) + (1+d*η)*δ*(1-e^2/2) - μ*e ∧
    ∀ t ∈ Icc a b, m.priced a e δ η μ t

def supports : Prop :=
  ∀ (x : ℝ → ℝ) (u v : ℝ), Global.Jet x u v → ∀ e : ℝ,
    ∃ f : ℝ → ℝ, f 0 = m.p (x 0) ∧ (∀ᶠ t in 𝓝 0, m.p (x t) ≤ f t) ∧
      Global.Jet f (m.dp (x 0) * u) (m.ddp (x 0) * u^2 + m.dp (x 0) * v) ∧
      Global.Jet (fun t => f t * (1 - (m.q (x t) - e)^2/2))
        (m.dY e (x 0) * u) (m.ddY e (x 0) * u^2 + m.dY e (x 0) * v) ∧
      ∃ w, Global.Jet (fun t => f t * (m.q (x t) - e)) (m.dB e (x 0) * u) w

end Base

structure Barrier extends Base where
  rule : Global.R295.VertexRule
  a : ℝ
  E : ℝ
  a_pos : 0 < a
  E_pos : 0 < E
  E_small : E < 1/2
  p_pos : ∀ t, a ≤ t → 0 < p t
  p_anti : AntitoneOn p (Ici a)
  p_cont : Continuous p
  q_cont : Continuous q
  q_bound : ∀ t, a ≤ t → |q t| ≤ E
  major : ∀ t, rule.cutoff ≤ t → Real.exp (-rule.envelope t) ≤ toBase.Y 0 t
  stop : ∀ t ∈ Icc a rule.cutoff, 0.65 ≤ toBase.Y 0 t
  S_pos : ∀ e ∈ Icc (-E) E, ∀ t, a ≤ t → 0 < toBase.S e t
  W_pos : ∀ e ∈ Icc (-E) E, ∀ t, a ≤ t → 0 < toBase.ddY e t
  prices : ∀ e ∈ Icc (-E) E, ∀ δ : ℝ, 0 < δ →
    ∃ η ∈ Icc (0:ℝ) 1, ∃ μ : ℝ, ∀ t, a ≤ t → toBase.priced a e δ η μ t
  support : toBase.supports

end Spencer.Closing
