module

public import Spencer.Global.R295.Frame
public import Spencer.Global.Vertex
public import Spencer.Global.MarginData

@[expose] public section

/-!
# A family of terminal barriers with cutoff-dependent rank prices

The bounded interval carries a smooth profile with exponential continuation.
For each positive cutoff, one price works simultaneously for all arguments.
-/

open Set
noncomputable section
namespace Spencer.Global.R295

def priceFactor (α : ℝ) : ℝ := 1 + α * (1/0.295 - 1)

/-- Numerical and variational inputs of the final rounding step.
The two cutoff regimes in the descent do not depend on this choice. -/
structure VertexRule where
  cutoff : ℝ
  envelope : ℝ → ℝ
  cost : ℝ → ℝ
  scaled : ∀ u, envelope (Round.alpha * u) = cost u
  vertex : ∀ {n : ℕ} (R : Profile), 0 < n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, |A i j| ≤ 1) →
    ∀ x ∈ cube n, R.value x = 0.65 / (n : ℝ) →
    ∀ Δ : ℝ, (∀ i, cutoff < Round.alpha * (Δ - ∑ j, A i j * x j) ∧
        cutoff < Round.alpha * (Δ + ∑ j, A i j * x j)) →
      (∑ i, (Real.exp (-cost (Δ - ∑ j, A i j * x j)) +
        Real.exp (-cost (Δ + ∑ j, A i j * x j)))) < 0.65 → Good A Δ

structure RankMargin where
  rule : VertexRule
  a : ℝ
  b : ℝ
  k : ℝ
  a_pos : 0 < a
  a_mid : a < rule.cutoff
  mid_b : rule.cutoff < b
  k_pos : 0 < k
  rate : ∀ t, b ≤ t → -rule.envelope t ≤ -rule.envelope b + -k * (t - b)
  kb : 2 < k * b
  p : ℝ → ℝ
  p' : ℝ → ℝ
  p'' : ℝ → ℝ
  dp : ∀ t, HasDerivAt p (p' t) t
  ddp : ∀ t, HasDerivAt p' (p'' t) t
  start : 1 < p a
  mid : 0.65 < p rule.cutoff
  join : -k * p b < p' b
  decreasing : ∀ t ∈ Icc a b, p' t < 0
  convex : ∀ t ∈ Icc a b, 0 ≤ p'' t
  psi_pos : ∀ t ∈ Icc a b, 0 < -t*p' t - 2*p t
  majorizes : ∀ t ∈ Icc (rule.cutoff : ℝ) b, Real.exp (-rule.envelope t) ≤ p t
  prices : ∀ θ : ℝ, 0 < θ → ∃ α ∈ Icc (0:ℝ) 1,
      k^2 ≤ (1 - α) * (k * b - 2) + priceFactor α * θ ∧
      ∀ t ∈ Icc a b, min θ (p'' t) ≤
        (1 - α) * (-t * p' t - 2 * p t) + priceFactor α * θ * p t

end Spencer.Global.R295
