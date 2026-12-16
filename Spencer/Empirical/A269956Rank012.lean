module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 12 through 12 -/

namespace Spencer.Empirical.A269956.Check

def last012 : Slice := ⟨467965,⟨-134934,511906,1839089,5694578⟩,⟨-247652,32494,94,442848⟩,⟨-72654,45018,274656,338647⟩,⟨⟨596299,-47647,-70665,-1814997⟩,⟨-47647,977671,-5946,232144⟩,⟨-70665,-5946,987287,489945⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges012 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank012 : scan 781 last012 ranges012 703 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
