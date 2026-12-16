module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel012

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l098_0 : check priceData P098 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l098_1 : check priceData P098 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l098_2 : check priceData P098 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l098_3 : check priceData P098 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l098_4 : check priceData P098 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft098 : checked priceData P098 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l098_0,l098_1,l098_2,l098_3,l098_4,Bool.and_self]

private theorem r098_0 : check priceData P098 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r098_1 : check priceData P098 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r098_2 : check priceData P098 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r098_3 : check priceData P098 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r098_4 : check priceData P098 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight098 : checked priceData P098 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r098_0,r098_1,r098_2,r098_3,r098_4,Bool.and_self]

end Spencer.Empirical.A269956
