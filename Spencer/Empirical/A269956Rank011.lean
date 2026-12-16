module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 11 through 11 -/

namespace Spencer.Empirical.A269956.Check

def last011 : Slice := ⟨439086,⟨-136020,508597,1902512,5953978⟩,⟨-246319,32255,46,451127⟩,⟨-71478,46990,234601,374326⟩,⟨⟨621898,-46327,-68896,-1882355⟩,⟨-46327,979296,-6507,159095⟩,⟨-68896,-6507,987197,462236⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges011 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank011 : scan 703 last011 ranges011 625 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
