module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel012

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l102_0 : check priceData P102 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l102_1 : check priceData P102 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l102_2 : check priceData P102 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l102_3 : check priceData P102 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l102_4 : check priceData P102 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft102 : checked priceData P102 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l102_0,l102_1,l102_2,l102_3,l102_4,Bool.and_self]

private theorem r102_0 : check priceData P102 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r102_1 : check priceData P102 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r102_2 : check priceData P102 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r102_3 : check priceData P102 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r102_4 : check priceData P102 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight102 : checked priceData P102 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r102_0,r102_1,r102_2,r102_3,r102_4,Bool.and_self]

end Spencer.Empirical.A269956
