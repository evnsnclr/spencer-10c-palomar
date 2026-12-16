module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel019

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l154_0 : check priceData P154 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l154_1 : check priceData P154 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l154_2 : check priceData P154 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l154_3 : check priceData P154 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l154_4 : check priceData P154 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft154 : checked priceData P154 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l154_0,l154_1,l154_2,l154_3,l154_4,Bool.and_self]

private theorem r154_0 : check priceData P154 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r154_1 : check priceData P154 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r154_2 : check priceData P154 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r154_3 : check priceData P154 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r154_4 : check priceData P154 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight154 : checked priceData P154 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r154_0,r154_1,r154_2,r154_3,r154_4,Bool.and_self]

end Spencer.Empirical.A269956
