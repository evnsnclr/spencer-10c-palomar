module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 7 through 7 -/

namespace Spencer.Empirical.A269956.Check

def last007 : Slice := ⟨286999,⟨-137208,499729,2144882,7281777⟩,⟨-240407,30511,10,476930⟩,⟨-66667,52540,22,506399⟩,⟨⟨742152,-37145,-43945,-2205877⟩,⟨-37145,988964,-4750,-86484⟩,⟨-43945,-4750,992071,318318⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges007 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank007 : scan 390 last007 ranges007 312 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
