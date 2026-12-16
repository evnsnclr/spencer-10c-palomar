module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l165_0 : check priceData P165 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l165_1 : check priceData P165 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l165_2 : check priceData P165 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l165_3 : check priceData P165 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l165_4 : check priceData P165 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft165 : checked priceData P165 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l165_0,l165_1,l165_2,l165_3,l165_4,Bool.and_self]

private theorem r165_0 : check priceData P165 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r165_1 : check priceData P165 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r165_2 : check priceData P165 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r165_3 : check priceData P165 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r165_4 : check priceData P165 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight165 : checked priceData P165 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r165_0,r165_1,r165_2,r165_3,r165_4,Bool.and_self]

end Spencer.Empirical.A269956
