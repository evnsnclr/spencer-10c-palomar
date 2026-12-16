module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 25 through 25 -/

namespace Spencer.Empirical.A269956.Check

def last025 : Slice := ⟨846588,⟨-84362,477291,723683,2518842⟩,⟨-264152,70068,46,601062⟩,⟨-75074,75317,643919,621162⟩,⟨⟨313855,44474,85315,-784104⟩,⟨44474,942965,-46534,1063789⟩,⟨85315,-46534,957772,533154⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 6250, 7500]⟩⟩
def ranges025 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank025 : scan 2578 last025 ranges025 2500 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
