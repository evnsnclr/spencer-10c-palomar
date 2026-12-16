module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel004

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l032_0 : check priceData P032 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l032_1 : check priceData P032 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l032_2 : check priceData P032 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft032 : checked priceData P032 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l032_0,l032_1,l032_2,Bool.and_self]

private theorem r032_0 : check priceData P032 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r032_1 : check priceData P032 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r032_2 : check priceData P032 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight032 : checked priceData P032 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r032_0,r032_1,r032_2,Bool.and_self]

end Spencer.Empirical.A269956
