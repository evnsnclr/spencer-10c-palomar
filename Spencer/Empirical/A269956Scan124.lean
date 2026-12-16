module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel015

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l124_0 : check priceData P124 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l124_1 : check priceData P124 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l124_2 : check priceData P124 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l124_3 : check priceData P124 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l124_4 : check priceData P124 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft124 : checked priceData P124 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l124_0,l124_1,l124_2,l124_3,l124_4,Bool.and_self]

private theorem r124_0 : check priceData P124 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r124_1 : check priceData P124 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r124_2 : check priceData P124 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r124_3 : check priceData P124 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r124_4 : check priceData P124 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight124 : checked priceData P124 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r124_0,r124_1,r124_2,r124_3,r124_4,Bool.and_self]

end Spencer.Empirical.A269956
