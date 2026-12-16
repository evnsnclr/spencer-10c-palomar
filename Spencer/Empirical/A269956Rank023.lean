module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 23 through 23 -/

namespace Spencer.Empirical.A269956.Check

def last023 : Slice := ⟨819791,⟨-89341,485995,792036,2736852⟩,⟨-263904,67867,22,601658⟩,⟨-75689,73568,670622,616429⟩,⟨⟨328074,37574,67031,-867332⟩,⟨37574,944785,-38379,1050699⟩,⟨67031,-38379,961625,555814⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 6250, 7500]⟩⟩
def ranges023 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank023 : scan 2421 last023 ranges023 2343 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
