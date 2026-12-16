module

public import Spencer.Global.Core

@[expose] public section

/-!
# Barriers using the number of active coordinates

If the coordinate resource is at most 0.295 at each active coordinate
and zero elsewhere, the dimension after removing the resource gradient
is at least nv/0.295. The extra multiplier α uses this lower bound.
-/

open Filter Set Topology
noncomputable section
namespace Spencer.Global.R295

/-- A row barrier admitting a second multiplier on the dimension estimate. -/
structure RankBarrier (lo hi : ℝ) where
  ok : ℝ → ℝ → Prop
  F : ℝ → ℝ → ℝ
  closed : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc lo hi ∧ ok p.1 p.2}
  cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
    {p : ℝ × ℝ | p.1 ∈ Icc lo hi ∧ ok p.1 p.2}
  down : ∀ {v w y}, v ∈ Icc lo hi → w ∈ Icc lo hi → w ≤ v → ok v y → ok w y
  D : ℝ → ℝ → ℝ
  W : ℝ → ℝ → ℝ
  fixed : ℝ → ℝ → Prop
  pos : ∀ {v y}, v ∈ Icc lo hi → ok v y → 0 < D v y
  local_ok : ∀ {v y}, v ∈ Icc lo hi → ok v y → ¬ fixed v y →
    ∀ᶠ p in 𝓝 (v,y), p.1 ∈ Icc lo hi → ok p.1 p.2
  support : ∀ {v y}, v ∈ Icc lo hi → ok v y → Supports F v y (D v y) (W v y)
  cap : ∀ {v θ}, v ∈ Icc lo hi → 0 < θ → ∃ α κ : ℝ, 0 ≤ α ∧ 0 < κ ∧
    ∀ y, ok v y → ∀ T : ℝ, T ≤ θ → (¬fixed v y → T ≤ max 0 (W v y)) →
      T ≤ (1 - α) * (2 * D v y) + (v + α * (v * (1/0.295 - 1))) * θ + κ * F v y

/-- A barrier that does not need the rank information sets α to zero. -/
def Barrier.withRank {lo hi : ℝ} (P : Barrier lo hi) : RankBarrier lo hi where
  ok := P.ok
  F := P.F
  closed := P.closed
  cont := P.cont
  down := P.down
  D := P.D
  W := P.W
  fixed := P.fixed
  pos := P.pos
  local_ok := P.local_ok
  support := P.support
  cap := by
    intro v θ hv hθ
    obtain ⟨κ,hκ,hcap⟩ := P.cap hv hθ
    refine ⟨0,κ,le_rfl,hκ,?_⟩
    simpa using hcap

end Spencer.Global.R295
