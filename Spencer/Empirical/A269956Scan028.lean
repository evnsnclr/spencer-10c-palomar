module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel003

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l028_0 : check priceData P028 735 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l028_1 : check priceData P028 735 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l028_2 : check priceData P028 735 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l028_3 : check priceData P028 735 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l028_4 : check priceData P028 735 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l028_5 : check priceData P028 735 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft028 : checked priceData P028 735 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l028_0,l028_1,l028_2,l028_3,l028_4,l028_5,Bool.and_self]

private theorem r028_0 : check priceData P028 735 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r028_1 : check priceData P028 735 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r028_2 : check priceData P028 735 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r028_3 : check priceData P028 735 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r028_4 : check priceData P028 735 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r028_5 : check priceData P028 735 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight028 : checked priceData P028 735 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r028_0,r028_1,r028_2,r028_3,r028_4,r028_5,Bool.and_self]

end Spencer.Empirical.A269956
