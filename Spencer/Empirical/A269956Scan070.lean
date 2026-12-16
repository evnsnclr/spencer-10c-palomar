module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel008

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l070_0 : check priceData P070 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l070_1 : check priceData P070 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l070_2 : check priceData P070 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l070_3 : check priceData P070 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l070_4 : check priceData P070 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft070 : checked priceData P070 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l070_0,l070_1,l070_2,l070_3,l070_4,Bool.and_self]

private theorem r070_0 : check priceData P070 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r070_1 : check priceData P070 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r070_2 : check priceData P070 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r070_3 : check priceData P070 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r070_4 : check priceData P070 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight070 : checked priceData P070 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r070_0,r070_1,r070_2,r070_3,r070_4,Bool.and_self]

end Spencer.Empirical.A269956
