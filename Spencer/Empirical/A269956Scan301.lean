module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel037

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l301_0 : check priceData P301 767 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l301_1 : check priceData P301 767 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l301_2 : check priceData P301 767 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l301_3 : check priceData P301 767 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft301 : checked priceData P301 767 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l301_0,l301_1,l301_2,l301_3,Bool.and_self]

private theorem r301_0 : check priceData P301 767 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r301_1 : check priceData P301 767 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r301_2 : check priceData P301 767 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r301_3 : check priceData P301 767 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight301 : checked priceData P301 767 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r301_0,r301_1,r301_2,r301_3,Bool.and_self]

end Spencer.Empirical.A269956
