module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel031

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l254_0 : check priceData P254 767 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l254_1 : check priceData P254 767 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l254_2 : check priceData P254 767 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft254 : checked priceData P254 767 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l254_0,l254_1,l254_2,Bool.and_self]

private theorem r254_0 : check priceData P254 767 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r254_1 : check priceData P254 767 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r254_2 : check priceData P254 767 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight254 : checked priceData P254 767 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r254_0,r254_1,r254_2,Bool.and_self]

end Spencer.Empirical.A269956
