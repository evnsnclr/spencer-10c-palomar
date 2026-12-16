module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel010

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l084_0 : check priceData P084 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l084_1 : check priceData P084 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l084_2 : check priceData P084 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l084_3 : check priceData P084 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l084_4 : check priceData P084 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft084 : checked priceData P084 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l084_0,l084_1,l084_2,l084_3,l084_4,Bool.and_self]

private theorem r084_0 : check priceData P084 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r084_1 : check priceData P084 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r084_2 : check priceData P084 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r084_3 : check priceData P084 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r084_4 : check priceData P084 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight084 : checked priceData P084 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r084_0,r084_1,r084_2,r084_3,r084_4,Bool.and_self]

end Spencer.Empirical.A269956
