module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 72 through 72 -/

namespace Spencer.Empirical.A269956.Check

def last072 : Slice := ⟨528306,⟨-2,339276,0,944898⟩,⟨-195588,64713,46,327945⟩,⟨-36913,11370,187048,1⟩,⟨⟨608151,159935,76622,-321641⟩,⟨159935,909065,-13617,456374⟩,⟨76622,-13617,957885,-197047⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[2500, 5000, 6250, 6875, 7187, 7500],[2500, 5000, 6250, 6875, 7500],[5000],[5000]⟩⟩
def ranges072 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank072 : scan 5937 last072 ranges072 5625 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
