module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel024

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l192_0 : check priceData P192 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l192_1 : check priceData P192 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l192_2 : check priceData P192 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l192_3 : check priceData P192 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l192_4 : check priceData P192 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft192 : checked priceData P192 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l192_0,l192_1,l192_2,l192_3,l192_4,Bool.and_self]

private theorem r192_0 : check priceData P192 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r192_1 : check priceData P192 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r192_2 : check priceData P192 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r192_3 : check priceData P192 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r192_4 : check priceData P192 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight192 : checked priceData P192 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r192_0,r192_1,r192_2,r192_3,r192_4,Bool.and_self]

end Spencer.Empirical.A269956
