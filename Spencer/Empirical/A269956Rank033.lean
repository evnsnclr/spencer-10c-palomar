module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 33 through 33 -/

namespace Spencer.Empirical.A269956.Check

def last033 : Slice := ⟨918120,⟨-65731,449880,510476,1912687⟩,⟨-262844,74516,46,578710⟩,⟨-73256,77522,567243,596103⟩,⟨⟨299450,67633,105474,-640534⟩,⟨67633,918208,-65494,995161⟩,⟨105474,-65494,942878,549594⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 6250, 7500]⟩⟩
def ranges033 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank033 : scan 3085 last033 ranges033 3046 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
