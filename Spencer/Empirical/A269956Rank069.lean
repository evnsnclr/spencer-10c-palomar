module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 69 through 69 -/

namespace Spencer.Empirical.A269956.Check

def last069 : Slice := ⟨644684,⟨-2,368928,0,1028440⟩,⟨-211772,72337,22,396792⟩,⟨-48477,23409,265905,100753⟩,⟨⟨496701,172585,73827,-335844⟩,⟨172585,894373,-35498,581617⟩,⟨73827,-35498,986916,3863⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges069 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank069 : scan 5312 last069 ranges069 5156 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
