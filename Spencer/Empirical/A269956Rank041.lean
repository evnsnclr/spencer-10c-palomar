module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 41 through 41 -/

namespace Spencer.Empirical.A269956.Check

def last041 : Slice := ⟨935935,⟨-54516,437161,400004,1662061⟩,⟨-259919,75705,46,555482⟩,⟨-72205,75529,520323,551507⟩,⟨⟨251020,95468,116616,-410642⟩,⟨95468,909697,-57943,891231⟩,⟨116616,-57943,958083,547119⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges041 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank041 : scan 3398 last041 ranges041 3359 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
