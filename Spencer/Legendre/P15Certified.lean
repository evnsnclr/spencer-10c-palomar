module

public import Spencer.Legendre.P15Assemble
public import Spencer.Legendre.P15Prices

@[expose] public section

/-! # The Legendre terminal barrier for the tilted rounding rule -/

noncomputable section
namespace Spencer.Legendre.P15

theorem compact : Compact raw a b l k E Global.R295.rule295Vertex :=
  compact_of S_pos W_pos prices

def certified : Barrier := compact.barrier

theorem certified_p (t : ℝ) (ht : t ≤ b) : certified.p t = p t :=
  raw.extend_p ht

end Spencer.Legendre.P15
