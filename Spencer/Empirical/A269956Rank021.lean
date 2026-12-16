module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 21 through 21 -/

namespace Spencer.Empirical.A269956.Check

def last021 : Slice := ⟨762868,⟨-100503,502860,937769,3222655⟩,⟨-263014,63431,46,591853⟩,⟨-76945,70035,714109,596414⟩,⟨⟨345065,24854,39378,-982040⟩,⟨24854,948975,-27254,1026507⟩,⟨39378,-27254,966684,578168⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges021 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank021 : scan 2187 last021 ranges021 2031 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
