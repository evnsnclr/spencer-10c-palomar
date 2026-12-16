module

public import Spencer.Empirical.WideDescent
public import Spencer.Empirical.A269956Smooth
public import Spencer.Empirical.A269956Shape
public import Spencer.Empirical.A269956Rank
public import Spencer.Legendre.A2698642Transition
public import Spencer.Legendre.P15Assemble
public import Spencer.Linear.Columns
public import Spencer.Global.R295.Coord
public import Spencer.Constant

@[expose] public section

/-! # Combining three early moments with the free terminal denominator -/
noncomputable section
namespace Spencer.Empirical.A2698642
open Global.R295 Legendre
open A269956 (shape lo shift_of_rank rank curv_continuous smooth_h smooth_g smooth_j smooth_p
    L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)

abbrev PriceTheorem := Wide.Prices lo (59/200) L Lp
    h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz

abbrev LateTheorem := Compact P15.raw P15.a P15.b P15.l P15.k P15.E rule295Vertex

theorem square_of_prices (pr : PriceTheorem) (cert : LateTheorem) (n : ℕ) :
    Linear.Bound n n ((1349321/500000)*Real.sqrt n) := by
  refine Legendre.A2698642.square_of_early cert polyProfile (shape.h_zero lo
    ⟨le_rfl,(shift_of_rank rank).range.le⟩) ?_ n
  intro m hm A ha u hu hv'
  exact Wide.descend smooth_h smooth_g smooth_j smooth_p shape (shift_of_rank rank)
    rank pr curv_continuous polyProfile A ha u hu hm hv'

theorem bounds_of_prices (pr : PriceTheorem) (cert : LateTheorem) :
    5 / Real.sqrt 8 ≤ Problem10c.C ∧ Problem10c.C ≤ 1349321/500000 :=
  ⟨Problem10c.hamming_lower Problem10c.least.1, Problem10c.least.2 fun n A ha =>
    Linear.zero_target (square_of_prices pr cert n) A ha⟩

end Spencer.Empirical.A2698642
