module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel006

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l051_0 : check priceData P051 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l051_1 : check priceData P051 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l051_2 : check priceData P051 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l051_3 : check priceData P051 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l051_4 : check priceData P051 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft051 : checked priceData P051 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l051_0,l051_1,l051_2,l051_3,l051_4,Bool.and_self]

private theorem r051_0 : check priceData P051 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r051_1 : check priceData P051 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r051_2 : check priceData P051 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r051_3 : check priceData P051 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r051_4 : check priceData P051 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight051 : checked priceData P051 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r051_0,r051_1,r051_2,r051_3,r051_4,Bool.and_self]

end Spencer.Empirical.A269956
