module

public import Spencer.Empirical.MixedCut

@[expose] public section

/-! # A matrix rank budget for stationary empirical moments

The residual matrix in the trace inequality is I−X. A multiple of the
stationary gradient may be subtracted from every transformed row separately,
so no inverse for X is needed.
-/

open Finset Module
noncomputable section
namespace Spencer.Empirical.Wide

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

def residual (X : κ → κ → ℝ) (l j : κ) := (if l = j then (1:ℝ) else 0) - X l j

def loss (X : κ → κ → ℝ) := ∑ l, ∑ j, residual X l j ^ 2

private lemma transform {ι : Type*} [Fintype ι]
    (X : κ → κ → ℝ) (P : κ → ι → ℝ) (Y : κ → ℝ) (H y a : ι → ℝ)
    (b : ℝ) (hz : (∑ i, (y i * H i) * a i) = 0) (l : κ) :
    (∑ i, b * (y i * ((∑ j, X l j * P j i) - Y l * H i)) * a i) +
      (∑ j, residual X l j * (b * ∑ i, (y i * P j i) * a i)) =
      b * ∑ i, (y i * P l i) * a i := by
  have h (i : ι) : b * (y i * ((∑ j, X l j * P j i) - Y l * H i)) * a i =
      (∑ j, X l j * (b * ((y i * P j i) * a i))) - b * Y l * ((y i * H i) * a i) := by
    rw [mul_sub,mul_sub,sub_mul]
    congr 1
    · simp only [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    · ring
  simp only [h,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero]
  rw [sum_comm]
  simp only [residual,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
    ↓reduceIte,← mul_sum]
  ring

theorem scaledCut
    (G : E) (b : Fin n → E) (W z y H : Fin n → ℝ)
    (P : κ → Fin n → ℝ) (X : κ → κ → ℝ) (Y : κ → ℝ) (S : Finset (Fin n))
    {ξ N τ u L : ℝ} (hξ : 0 < ξ) (hn : 0 < n) (hL : 0 < L) (hu : 0 ≤ u)
    (hb : ∀ i, ‖b i‖^2 ≤ N) (hW : ∀ i, i ∉ S → 0 < W i)
    (hz : ∀ i, z i = y i ^ 2 / L) (hτ : loss X ≤ τ)
    (hr : ∀ i, i ∉ S → 2 * u * z i * (∑ l, ((∑ j, X l j * P j i) - Y l * H i)^2) ≤
      (τ - loss X) * W i)
    (h0 : ∀ w : E, inner ℝ G w = 0 → (∀ i ∈ S, inner ℝ (b i) w = 0) →
      (∑ i, (y i * H i) * inner ℝ (b i) w) = 0)
    (h : ∀ w : E, inner ℝ G w = 0 → (∀ i ∈ S, inner ℝ (b i) w = 0) →
      ξ * ‖w‖^2 ≤ (∑ i, W i * (inner ℝ (b i) w)^2) +
        2 * u / (n * L) * (∑ l, (∑ i, (y i * P l i) * inner ℝ (b i) w)^2)) :
    ((finrank ℝ E : ℝ) - 1 - τ - S.card) * ξ ≤
      (∑ i, if i ∈ S then 0 else W i) * N := by
  have hn' : 0 < (n : ℝ) := by positivity
  let d := 2 * u / (n * L)
  have hd : 0 ≤ d := by unfold d; positivity
  let A := fun l => Real.sqrt d • ∑ i, (y i * P l i) • b i
  let R := fun l i => Real.sqrt d * (y i * ((∑ j, X l j * P j i) - Y l * H i))
  let K := fun _ : Fin n => (τ - loss X) / n
  refine mixedCut G b W A R (residual X) K S hξ hb hW
    (fun _ => div_nonneg (sub_nonneg.mpr hτ) hn'.le) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := hr i hi
    rw [hz i] at hi'
    simp only [R,K,mul_pow,Real.sq_sqrt hd,← mul_sum,d]
    apply (mul_le_mul_iff_right₀ hn').mp
    generalize (∑ l, ((∑ j, X l j * P j i) - Y l * H i)^2) = T at hi' ⊢
    convert hi' using 1 <;> first | rfl | field_simp
  · simp only [K,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne']
    exact le_of_eq (sub_add_cancel τ (loss X))
  · intro w hw hs
    simp only [A,real_inner_smul_left,sum_inner,mul_pow,Real.sq_sqrt hd,← mul_sum]
    exact h w hw hs
  · intro w hw hs l
    simp only [A,real_inner_smul_left,sum_inner]
    exact transform X P Y H y (fun i => inner ℝ (b i) w) (Real.sqrt d) (h0 w hw hs) l

end Spencer.Empirical.Wide
