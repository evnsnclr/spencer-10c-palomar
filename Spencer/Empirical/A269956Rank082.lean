module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 82 through 82 -/

namespace Spencer.Empirical.A269956.Check

def last082 : Slice := ⟨352469,⟨-2,128929,0,401924⟩,⟨-104087,7583,268171,29448⟩,⟨-9839,32986,38210,22010⟩,⟨⟨958307,-15261,85103,107136⟩,⟨-15261,992057,15947,164516⟩,⟨85103,15947,728206,-352217⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges082 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank082 : scan 8437 last082 ranges082 8125 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
