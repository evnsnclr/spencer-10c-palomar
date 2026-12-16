module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 59 through 59 -/

namespace Spencer.Empirical.A269956.Check

def last059 : Slice := ⟨892123,⟨-27932,413920,182329,1292418⟩,⟨-246686,76868,1,501785⟩,⟨-67432,60781,440023,392583⟩,⟨⟨311757,113940,114764,-423169⟩,⟨113940,876195,-69889,840697⟩,⟨114764,-69889,956070,379678⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges059 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank059 : scan 4101 last059 ranges059 4062 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
