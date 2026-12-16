module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 57 through 57 -/

namespace Spencer.Empirical.A269956.Check

def last057 : Slice := ⟨902292,⟨-30891,416382,204145,1322935⟩,⟨-248605,76828,46,507743⟩,⟨-68214,63064,450705,413204⟩,⟨⟨302264,109649,115909,-428038⟩,⟨109649,876840,-70706,851844⟩,⟨115909,-70706,954616,403860⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges057 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank057 : scan 4023 last057 ranges057 3984 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
