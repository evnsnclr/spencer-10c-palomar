module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel010

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l080_0 : check priceData P080 671 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l080_1 : check priceData P080 671 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l080_2 : check priceData P080 671 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l080_3 : check priceData P080 671 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l080_4 : check priceData P080 671 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l080_5 : check priceData P080 671 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l080_6 : check priceData P080 671 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft080 : checked priceData P080 671 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l080_0,l080_1,l080_2,l080_3,l080_4,l080_5,l080_6,Bool.and_self]

private theorem r080_0 : check priceData P080 671 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r080_1 : check priceData P080 671 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r080_2 : check priceData P080 671 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r080_3 : check priceData P080 671 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r080_4 : check priceData P080 671 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r080_5 : check priceData P080 671 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r080_6 : check priceData P080 671 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight080 : checked priceData P080 671 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r080_0,r080_1,r080_2,r080_3,r080_4,r080_5,r080_6,Bool.and_self]

end Spencer.Empirical.A269956
