module

public import Spencer.Legendre.A2698642Switch
public import Spencer.Legendre.Transition

@[expose] public section

/-! # Transition from the empirical width bound to the homogeneous score -/
open Finset
noncomputable section
namespace Spencer.Legendre.A2698642
open Global.R295
open Spencer.Empirical.A269956 (L h lo start_eq)

theorem square_of_early (cert : Compact P15.raw P15.a P15.b P15.l P15.k P15.E rule295Vertex)
    (R : Profile) (h₀ : h lo 0 = 0)
    (hearly : ∀ {n : ℕ}, 18 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |A i j| ≤ 1) → ∀ u ∈ cube n, lo < R.value u →
      ∃ x ∈ cube n, R.value x = lo ∧ (∀ i, (shifted A u x i)^2 ≤ L lo) ∧
        (∑ i, h lo ((shifted A u x i)^2 / L lo)) ≤ n*lo)
    (n : ℕ) : Linear.Bound n n ((1349321/500000)*√(n:ℝ)) := by
  exact Legendre.square_of_early cert R (by norm_num) (by norm_num)
    (by norm_num [lo]) (by norm_num [β,lo]) (by norm_num [T,lo,Round.gamma])
    (by norm_num [T,P15.b]) (by norm_num [P15.a,T,H]) (by norm_num [H])
    (by rw [start_eq]; norm_num [lo,H]) h₀ switch_strict hearly n

end Spencer.Legendre.A2698642
