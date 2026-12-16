module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel030

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l241_0 : check priceData P241 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l241_1 : check priceData P241 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l241_2 : check priceData P241 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft241 : checked priceData P241 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l241_0,l241_1,l241_2,Bool.and_self]

private theorem r241_0 : check priceData P241 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r241_1 : check priceData P241 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r241_2 : check priceData P241 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight241 : checked priceData P241 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r241_0,r241_1,r241_2,Bool.and_self]

end Spencer.Empirical.A269956
