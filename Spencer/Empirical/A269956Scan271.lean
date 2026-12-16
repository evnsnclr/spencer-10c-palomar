module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel033

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l271_0 : check priceData P271 671 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l271_1 : check priceData P271 671 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l271_2 : check priceData P271 671 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l271_3 : check priceData P271 671 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft271 : checked priceData P271 671 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l271_0,l271_1,l271_2,l271_3,Bool.and_self]

private theorem r271_0 : check priceData P271 671 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r271_1 : check priceData P271 671 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r271_2 : check priceData P271 671 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r271_3 : check priceData P271 671 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight271 : checked priceData P271 671 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r271_0,r271_1,r271_2,r271_3,Bool.and_self]

end Spencer.Empirical.A269956
