module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 10 through 10 -/

namespace Spencer.Empirical.A269956.Check

def last010 : Slice := ⟨406615,⟨-136885,505382,1966184,6240843⟩,⟨-244923,31909,22,458310⟩,⟨-70253,48880,193785,411091⟩,⟨⟨649753,-44473,-66020,-1954090⟩,⟨-44473,981046,-6828,88878⟩,⟨-66020,-6828,987374,434440⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges010 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank010 : scan 625 last010 ranges010 546 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
