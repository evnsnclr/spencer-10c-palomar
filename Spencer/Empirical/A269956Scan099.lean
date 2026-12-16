module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel012

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l099_0 : check priceData P099 703 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l099_1 : check priceData P099 703 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l099_2 : check priceData P099 703 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l099_3 : check priceData P099 703 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l099_4 : check priceData P099 703 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l099_5 : check priceData P099 703 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l099_6 : check priceData P099 703 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft099 : checked priceData P099 703 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l099_0,l099_1,l099_2,l099_3,l099_4,l099_5,l099_6,Bool.and_self]

private theorem r099_0 : check priceData P099 703 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r099_1 : check priceData P099 703 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r099_2 : check priceData P099 703 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r099_3 : check priceData P099 703 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r099_4 : check priceData P099 703 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r099_5 : check priceData P099 703 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r099_6 : check priceData P099 703 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight099 : checked priceData P099 703 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r099_0,r099_1,r099_2,r099_3,r099_4,r099_5,r099_6,Bool.and_self]

end Spencer.Empirical.A269956
