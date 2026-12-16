module

public import Spencer.Empirical.Params
public import Spencer.Empirical.WideData

@[expose] public section

/-! # Resource-adjusted objective for three empirical moments -/
noncomputable section
namespace Spencer.Empirical.Wide
open Global.Moving (frac)

def objective {n : ℕ} (lo r : ℝ) (L : ℝ → ℝ) (h g j p : ℝ → ℝ → ℝ) (v : ℝ) (y : Fin n → ℝ) :=
  ∑ i, (h v (frac L v (y i)) +
    extra lo r v (moment L g v y) (moment L j v y) (moment L p v y) - v)

end Spencer.Empirical.Wide
