module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel033

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l269_0 : check priceData P269 671 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l269_1 : check priceData P269 671 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l269_2 : check priceData P269 671 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l269_3 : check priceData P269 671 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft269 : checked priceData P269 671 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l269_0,l269_1,l269_2,l269_3,Bool.and_self]

private theorem r269_0 : check priceData P269 671 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r269_1 : check priceData P269 671 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r269_2 : check priceData P269 671 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r269_3 : check priceData P269 671 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight269 : checked priceData P269 671 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r269_0,r269_1,r269_2,r269_3,Bool.and_self]

end Spencer.Empirical.A269956
