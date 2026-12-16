module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 0 through 0 -/

namespace Spencer.Empirical.A269956.Check

def last000 : Slice := ⟨55690,⟨-145072,538770,2280685,9536550⟩,⟨-233676,27534,22,495122⟩,⟨-70597,46826,10,524191⟩,⟨⟨965427,-7687,-4468,-2730594⟩,⟨-7687,998291,-993,238140⟩,⟨-4468,-993,999423,164235⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000],[5000],[5000],[5000]⟩⟩
def ranges000 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank000 : scan 39 last000 ranges000 0 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
