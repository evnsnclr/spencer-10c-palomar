module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 52 through 52 -/

namespace Spencer.Empirical.A269956.Check

def last052 : Slice := ⟨922297,⟨-38327,422523,261387,1409910⟩,⟨-252918,76617,22,522534⟩,⟨-69847,68121,476073,461999⟩,⟨⟨285683,99732,117581,-448047⟩,⟨99732,881041,-72409,879196⟩,⟨117581,-72409,950610,456331⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 7500]⟩⟩
def ranges052 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank052 : scan 3828 last052 ranges052 3789 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
