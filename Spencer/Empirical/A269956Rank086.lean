module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 86 through 86 -/

namespace Spencer.Empirical.A269956.Check

def last086 : Slice := ⟨335448,⟨-2,63310,0,205538⟩,⟨-29891,2,101316,0⟩,⟨-44458,2,149831,0⟩,⟨⟨990920,-5027,44094,3017⟩,⟨-5027,996115,34291,23007⟩,⟨44094,34291,697282,-139358⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500, 8750],[5000, 7500],[5000, 7500, 8750],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges086 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank086 : scan 10000 last086 ranges086 9687 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
