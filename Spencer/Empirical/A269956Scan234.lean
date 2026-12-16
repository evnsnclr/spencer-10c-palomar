module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel029

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l234_0 : check priceData P234 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l234_1 : check priceData P234 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l234_2 : check priceData P234 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft234 : checked priceData P234 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l234_0,l234_1,l234_2,Bool.and_self]

private theorem r234_0 : check priceData P234 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r234_1 : check priceData P234 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r234_2 : check priceData P234 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight234 : checked priceData P234 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r234_0,r234_1,r234_2,Bool.and_self]

end Spencer.Empirical.A269956
