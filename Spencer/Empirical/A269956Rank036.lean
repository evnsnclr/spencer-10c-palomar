module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 36 through 36 -/

namespace Spencer.Empirical.A269956.Check

def last036 : Slice := ⟨927195,⟨-61578,444827,467918,1810453⟩,⟨-261951,75062,0,570378⟩,⟨-72892,77086,547789,581670⟩,⟨⟨275621,80025,107979,-533484⟩,⟨80025,915125,-60274,939096⟩,⟨107979,-60274,953083,568746⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges036 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank036 : scan 3203 last036 ranges036 3164 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
