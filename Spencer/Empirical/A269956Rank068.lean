module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 68 through 68 -/

namespace Spencer.Empirical.A269956.Check

def last068 : Slice := ⟨679245,⟨-2,377217,0,1069639⟩,⟨-217265,74226,10,415710⟩,⟨-52001,28755,291232,139350⟩,⟨⟨467624,166973,84040,-347862⟩,⟨166973,889106,-42712,629866⟩,⟨84040,-42712,982085,51091⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges068 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank068 : scan 5156 last068 ranges068 5000 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
