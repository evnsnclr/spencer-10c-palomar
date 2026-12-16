module

public import Spencer.Empirical.Data
public import Spencer.Global.MovingBase

@[expose] public section

/-! # Resource reparametrization and centered empirical objective -/
open Set
noncomputable section
namespace Spencer.Empirical
open Global.Moving (frac)

def scale (a : ℝ) : ℝ := Real.sqrt (a/(3/40))
def level (n : ℕ) (a : ℝ) : ℝ := a + (scale a - 1) / n
def speed (n : ℕ) (a : ℝ) : ℝ := 1 + 1 / (2 * (3/40) * scale a * n)

variable {n : ℕ}
def moment (L : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (v : ℝ) (y : Fin n → ℝ) :=
  (∑ i, g v (frac L v (y i))) / n

def objective (L : ℝ → ℝ) (h g : ℝ → ℝ → ℝ) (v : ℝ) (y : Fin n → ℝ) :=
  ∑ i, (h v (frac L v (y i)) + extra (3/40) (59/200) v (moment L g v y) - v)

end Spencer.Empirical
