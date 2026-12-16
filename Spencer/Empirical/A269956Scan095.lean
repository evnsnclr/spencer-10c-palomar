module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel011

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l095_0 : check priceData P095 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l095_1 : check priceData P095 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l095_2 : check priceData P095 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l095_3 : check priceData P095 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l095_4 : check priceData P095 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft095 : checked priceData P095 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l095_0,l095_1,l095_2,l095_3,l095_4,Bool.and_self]

private theorem r095_0 : check priceData P095 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r095_1 : check priceData P095 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r095_2 : check priceData P095 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r095_3 : check priceData P095 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r095_4 : check priceData P095 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight095 : checked priceData P095 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r095_0,r095_1,r095_2,r095_3,r095_4,Bool.and_self]

end Spencer.Empirical.A269956
