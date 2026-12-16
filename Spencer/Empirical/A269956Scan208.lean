module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel026

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l208_0 : check priceData P208 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l208_1 : check priceData P208 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l208_2 : check priceData P208 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l208_3 : check priceData P208 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l208_4 : check priceData P208 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft208 : checked priceData P208 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l208_0,l208_1,l208_2,l208_3,l208_4,Bool.and_self]

private theorem r208_0 : check priceData P208 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r208_1 : check priceData P208 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r208_2 : check priceData P208 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r208_3 : check priceData P208 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r208_4 : check priceData P208 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight208 : checked priceData P208 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r208_0,r208_1,r208_2,r208_3,r208_4,Bool.and_self]

end Spencer.Empirical.A269956
