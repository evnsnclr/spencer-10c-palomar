module

public import Spencer.Empirical.WideInterpolation

@[expose] public section

/-! # From row supports and corner certificates to the matrix bound

The observed row averages satisfy both sides of each support inequality.
Each side may have its own nonnegative multiplier. The certificate can vary
with the resource level, including at strip boundaries.
-/

open Finset Set
namespace Spencer.Empirical.Wide

def Support (v : ℝ) (h g : ℝ → ℝ → ℝ) (l u : ℝ) : Prop :=
  (∃ d : ℝ, 0 ≤ d ∧ ∀ z ∈ Icc (0:ℝ) 1, -g v z ≤ -l + d*(h v z - v)) ∧
   ∃ d : ℝ, 0 ≤ d ∧ ∀ z ∈ Icc (0:ℝ) 1, g v z ≤ u + d*(h v z - v)

theorem Support.mean {v : ℝ} {h g : ℝ → ℝ → ℝ} {f l u : ℝ} (hf : Support v h g l u)
    {n : ℕ} (hn : 0 < n) {z : Fin n → ℝ} (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hh : (∑ i, h v (z i)) ≤ n*v) (hg : (∑ i, g v (z i)) = n*f) :
    f ∈ Icc l u := by
  have hn' : 0 < (n : ℝ) := by positivity
  obtain ⟨⟨dl,hl,hl'⟩,du,hu,hu'⟩ := hf
  have ht := sum_le_sum (s := univ) fun i _ => hl' _ (hz i)
  have ht' := sum_le_sum (s := univ) fun i _ => hu' _ (hz i)
  simp only [sum_neg_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,hg] at ht ht'
  constructor
  · apply (mul_le_mul_iff_right₀ hn').mp
    linarith only [ht, mul_le_mul_of_nonneg_left hh hl]
  · apply (mul_le_mul_iff_right₀ hn').mp
    linarith only [ht', mul_le_mul_of_nonneg_left hh hu]

def Strip (lo r : ℝ) (β β' : ℝ → ℝ)
    (h hz hzz g gz gzz j jz jzz p pz pzz : ℝ → ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ τ : ℝ, τ ≤ (1/r - 1)*v*β' v - β v ∧ τ ≤ (1-β v)/r - 1 ∧
    ∃ f₀ f₁ e₀ e₁ m₀ m₁ : ℝ, -0.2 ≤ f₀ ∧ f₁ ≤ 0.8 ∧
      Support v h g f₀ f₁ ∧ Support v h j e₀ e₁ ∧ Support v h p m₀ m₁ ∧
      ∃ (X : Fin 3 → Fin 3 → ℝ) (Y : Fin 3 → ℝ), loss X ≤ τ ∧
        ∀ F ∈ ({f₀,f₁} : Set ℝ), ∀ E ∈ ({e₀,e₁} : Set ℝ), ∀ M ∈ ({m₀,m₁} : Set ℝ),
          ∀ x ∈ Icc (0:ℝ) 1, rankAt lo r hz hzz gz gzz jz jzz pz pzz v x τ X Y F E M

theorem Rank.of_strips {lo r : ℝ} {β β' : ℝ → ℝ}
    {h hz hzz g gz gzz j jz jzz p pz pzz : ℝ → ℝ → ℝ}
    (hs : ∀ v ∈ Icc lo r, Strip lo r β β' h hz hzz g gz gzz j jz jzz p pz pzz v) :
    Rank lo r β β' h hz hzz g gz gzz j jz jzz p pz pzz := by
  intro v hv n hn z hz' hh f e m hf he hm
  obtain ⟨τ,hd,hc,f₀,f₁,e₀,e₁,m₀,m₁,hl,hu,hf',he',hm',X,Y,hX,hB⟩ := hs v hv
  have h1 := hf'.mean hn hz' hh hf
  have h2 := he'.mean hn hz' hh he
  have h3 := hm'.mean hn hz' hh hm
  have hτ : 0 ≤ τ := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans hX
  refine ⟨⟨hl.trans h1.1,h1.2.trans hu⟩,τ,hτ,hd,hc,X,Y,hX,?_⟩
  intro x hx
  have ha : 0 ≤ 2 * progress lo r v * x := mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr (hv.1.trans hv.2)))) hx.1
  have ht := rankAt.box ha h1 h2 h3 fun _ hF _ hE _ hM => hB _ hF _ hE _ hM x hx
  exact ⟨ht.pos ha hX, le_of_lt ht⟩

end Spencer.Empirical.Wide
