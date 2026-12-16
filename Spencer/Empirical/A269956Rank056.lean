module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 56 through 56 -/

namespace Spencer.Empirical.A269956.Check

def last056 : Slice := ⟨906925,⟨-32376,417607,215289,1339338⟩,⟨-249523,76798,22,510709⟩,⟨-68576,64150,455949,423296⟩,⟨⟨298121,107578,116385,-431095⟩,⟨107578,877377,-71094,857313⟩,⟨116385,-71094,953852,415291⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 7500]⟩⟩
def ranges056 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank056 : scan 3984 last056 ranges056 3945 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
