module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel031

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l255_0 : check priceData P255 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l255_1 : check priceData P255 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l255_2 : check priceData P255 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft255 : checked priceData P255 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l255_0,l255_1,l255_2,Bool.and_self]

private theorem r255_0 : check priceData P255 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r255_1 : check priceData P255 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r255_2 : check priceData P255 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight255 : checked priceData P255 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r255_0,r255_1,r255_2,Bool.and_self]

end Spencer.Empirical.A269956
