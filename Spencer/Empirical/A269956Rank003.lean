module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 3 through 3 -/

namespace Spencer.Empirical.A269956.Check

def last003 : Slice := ⟨153649,⟨-140602,514311,2254602,8815142⟩,⟨-235781,28549,22,489279⟩,⟨-66954,50752,22,543457⟩,⟨⟨877322,-25116,-18969,-2544072⟩,⟨-25116,993722,-3524,54628⟩,⟨-18969,-3524,996953,172719⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges003 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank003 : scan 156 last003 ranges003 117 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
