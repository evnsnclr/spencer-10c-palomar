module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 39 through 39 -/

namespace Spencer.Empirical.A269956.Check

def last039 : Slice := ⟨933412,⟨-57369,440131,426809,1718901⟩,⟨-260817,75481,4,561557⟩,⟨-72498,76291,531004,564453⟩,⟨⟨256565,91336,113736,-442171⟩,⟨91336,912422,-57185,905039⟩,⟨113736,-57185,958060,560071⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges039 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank039 : scan 3320 last039 ranges039 3281 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
