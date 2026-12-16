module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 83 through 83 -/

namespace Spencer.Empirical.A269956.Check

def last083 : Slice := ⟨320478,⟨-2,108464,0,338743⟩,⟨-85103,3646,231932,13753⟩,⟨-8103,29339,30575,12206⟩,⟨⟨985422,-9084,52265,80111⟩,⟨-9084,992822,21044,164783⟩,⟨52265,21044,725107,-292507⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges083 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank083 : scan 8750 last083 ranges083 8437 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
