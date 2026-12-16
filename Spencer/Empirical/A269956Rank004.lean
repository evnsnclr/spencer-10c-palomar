module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 4 through 4 -/

namespace Spencer.Empirical.A269956.Check

def last004 : Slice := ⟨183158,⟨-139366,509115,2238097,8449552⟩,⟨-236532,28894,1,487373⟩,⟨-66330,51399,4,540349⟩,⟨⟨851555,-28209,-23832,-2484208⟩,⟨-28209,992647,-3921,-12770⟩,⟨-23832,-3921,995989,209037⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges004 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank004 : scan 195 last004 ranges004 156 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
