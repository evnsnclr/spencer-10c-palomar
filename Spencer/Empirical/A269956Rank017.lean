module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 17 through 17 -/

namespace Spencer.Empirical.A269956.Check

def last017 : Slice := ⟨644449,⟨-120010,523776,1302383,4279325⟩,⟨-258234,44498,4,482891⟩,⟨-77915,56594,674436,469259⟩,⟨⟨426358,-15723,-22032,-1292024⟩,⟨-15723,965329,-5975,814959⟩,⟨-22032,-5975,982282,607894⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[2500, 5000],[2500, 5000],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges017 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank017 : scan 1562 last017 ranges017 1406 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
