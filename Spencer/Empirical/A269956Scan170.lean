module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel021

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l170_0 : check priceData P170 767 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l170_1 : check priceData P170 767 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l170_2 : check priceData P170 767 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l170_3 : check priceData P170 767 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l170_4 : check priceData P170 767 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft170 : checked priceData P170 767 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l170_0,l170_1,l170_2,l170_3,l170_4,Bool.and_self]

private theorem r170_0 : check priceData P170 767 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r170_1 : check priceData P170 767 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r170_2 : check priceData P170 767 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r170_3 : check priceData P170 767 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r170_4 : check priceData P170 767 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight170 : checked priceData P170 767 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r170_0,r170_1,r170_2,r170_3,r170_4,Bool.and_self]

end Spencer.Empirical.A269956
