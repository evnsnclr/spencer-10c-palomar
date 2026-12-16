module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel015

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l125_0 : check priceData P125 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l125_1 : check priceData P125 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l125_2 : check priceData P125 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l125_3 : check priceData P125 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l125_4 : check priceData P125 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft125 : checked priceData P125 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l125_0,l125_1,l125_2,l125_3,l125_4,Bool.and_self]

private theorem r125_0 : check priceData P125 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r125_1 : check priceData P125 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r125_2 : check priceData P125 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r125_3 : check priceData P125 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r125_4 : check priceData P125 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight125 : checked priceData P125 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r125_0,r125_1,r125_2,r125_3,r125_4,Bool.and_self]

end Spencer.Empirical.A269956
