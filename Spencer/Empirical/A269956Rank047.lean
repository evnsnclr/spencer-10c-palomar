module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 47 through 47 -/

namespace Spencer.Empirical.A269956.Check

def last047 : Slice := ⟨934056,⟨-45777,428904,322566,1513670⟩,⟨-256527,76262,22,537384⟩,⟨-71112,72159,493620,506291⟩,⟨⟨264842,96321,116627,-429667⟩,⟨96321,892623,-65360,878137⟩,⟨116627,-65360,954996,510211⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges047 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank047 : scan 3632 last047 ranges047 3593 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
