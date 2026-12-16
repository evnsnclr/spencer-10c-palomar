module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 74 through 74 -/

namespace Spencer.Empirical.A269956.Check

def last074 : Slice := ⟨489023,⟨-2,303235,0,873754⟩,⟨-180947,51488,24984,251338⟩,⟨-24500,13538,119591,0⟩,⟨⟨682515,122109,87592,-240122⟩,⟨122109,927173,1759,383116⟩,⟨87592,1759,927248,-370662⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges074 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank074 : scan 6250 last074 ranges074 6093 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
