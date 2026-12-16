module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 73 through 73 -/

namespace Spencer.Empirical.A269956.Check

def last073 : Slice := ⟨507002,⟨-2,315878,0,891112⟩,⟨-185651,55899,6102,277993⟩,⟨-28158,12393,140020,1⟩,⟨⟨661857,136937,80405,-278902⟩,⟨136937,918108,-747,399937⟩,⟨80405,-747,942595,-314262⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges073 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank073 : scan 6093 last073 ranges073 5937 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
