module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 44 through 44 -/

namespace Spencer.Empirical.A269956.Check

def last044 : Slice := ⟨936929,⟨-50176,432922,360712,1583956⟩,⟨-258352,75979,10,546218⟩,⟨-71706,74042,506590,530044⟩,⟨⟨252077,98977,116383,-400020⟩,⟨98977,904437,-61867,878976⟩,⟨116383,-61867,955702,532537⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges044 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank044 : scan 3515 last044 ranges044 3476 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
