module

public import Spencer.Legendre.Mass

@[expose] public section

/-! # The two signed margin numerators for each row -/
noncomputable section
namespace Spencer.Legendre

def margins {n : ℕ} (c : ℝ) (y : Fin n → ℝ) (i : Bool × Fin n) :=
  if i.1 then c + y i.2 else c - y i.2

end Spencer.Legendre
