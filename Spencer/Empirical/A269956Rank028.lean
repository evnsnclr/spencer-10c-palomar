module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 28 through 28 -/

namespace Spencer.Empirical.A269956.Check

def last028 : Slice := ⟨882279,⟨-76720,464813,627825,2230833⟩,⟨-264081,72705,46,594971⟩,⟨-74245,77177,607488,618312⟩,⟨⟨304578,57274,99201,-703307⟩,⟨57274,934445,-55453,1041822⟩,⟨99201,-55453,949038,543270⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 6250, 6875, 7500]⟩⟩
def ranges028 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank028 : scan 2812 last028 ranges028 2734 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
