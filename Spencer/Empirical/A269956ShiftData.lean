module

public import Spencer.Empirical.A269956Data

@[expose] public section

/-! # Inverse resource shift in the normalized progress variable -/

namespace Spencer.Empirical.A269956
open Spencer.Global.Bivar

def σnum : B := [[0], [10261800000000], [816516000000000], [-5323029600000000], [21789658800000000], [-54331275600000000], [80988364800000000], [-70549765200000000], [33155010900000000], [-6496021200000000]]

noncomputable def σ (v : ℝ) : ℝ := eval σnum (coord v) 0 / D
noncomputable def σp (v : ℝ) : ℝ := eval (dx σnum) (coord v) 0 / (D * Δ)

end Spencer.Empirical.A269956
