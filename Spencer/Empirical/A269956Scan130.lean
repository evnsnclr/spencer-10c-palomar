module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel016

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l130_0 : check priceData P130 703 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l130_1 : check priceData P130 703 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l130_2 : check priceData P130 703 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l130_3 : check priceData P130 703 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l130_4 : check priceData P130 703 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l130_5 : check priceData P130 703 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l130_6 : check priceData P130 703 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft130 : checked priceData P130 703 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l130_0,l130_1,l130_2,l130_3,l130_4,l130_5,l130_6,Bool.and_self]

private theorem r130_0 : check priceData P130 703 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r130_1 : check priceData P130 703 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r130_2 : check priceData P130 703 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r130_3 : check priceData P130 703 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r130_4 : check priceData P130 703 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r130_5 : check priceData P130 703 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r130_6 : check priceData P130 703 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight130 : checked priceData P130 703 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r130_0,r130_1,r130_2,r130_3,r130_4,r130_5,r130_6,Bool.and_self]

end Spencer.Empirical.A269956
