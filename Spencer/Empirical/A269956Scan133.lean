module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel016

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l133_0 : check priceData P133 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l133_1 : check priceData P133 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l133_2 : check priceData P133 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l133_3 : check priceData P133 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l133_4 : check priceData P133 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft133 : checked priceData P133 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l133_0,l133_1,l133_2,l133_3,l133_4,Bool.and_self]

private theorem r133_0 : check priceData P133 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r133_1 : check priceData P133 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r133_2 : check priceData P133 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r133_3 : check priceData P133 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r133_4 : check priceData P133 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight133 : checked priceData P133 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r133_0,r133_1,r133_2,r133_3,r133_4,Bool.and_self]

end Spencer.Empirical.A269956
