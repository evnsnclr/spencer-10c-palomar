module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 43 through 43 -/

namespace Spencer.Empirical.A269956.Check

def last043 : Slice := ⟨937115,⟨-51630,434309,373682,1609038⟩,⟨-258904,75895,46,549315⟩,⟨-71881,74583,510690,537462⟩,⟨⟨250357,98644,116478,-398347⟩,⟨98644,906970,-60669,881855⟩,⟨116478,-60669,956210,538059⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges043 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank043 : scan 3476 last043 ranges043 3437 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
