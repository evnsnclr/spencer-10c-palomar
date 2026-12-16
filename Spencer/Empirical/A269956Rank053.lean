module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 53 through 53 -/

namespace Spencer.Empirical.A269956.Check

def last053 : Slice := ⟨918941,⟨-36839,421287,249639,1391409⟩,⟨-252112,76671,22,519583⟩,⟨-69554,67188,471351,452587⟩,⟨⟨288169,101633,117390,-443062⟩,⟨101633,879892,-72124,873668⟩,⟨117390,-72124,951442,446803⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 7500]⟩⟩
def ranges053 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank053 : scan 3867 last053 ranges053 3828 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
