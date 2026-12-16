module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 76 through 76 -/

namespace Spencer.Empirical.A269956.Check

def last076 : Slice := ⟨462903,⟨-2,276535,0,823973⟩,⟨-171788,42169,116918,198574⟩,⟨-29082,16261,136944,4⟩,⟨⟨727586,93081,101126,-161548⟩,⟨93081,942751,4527,340750⟩,⟨101126,4527,892544,-455928⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000],[5000],[5000, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges076 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank076 : scan 6562 last076 ranges076 6406 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
