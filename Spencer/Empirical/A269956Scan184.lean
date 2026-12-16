module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel023

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l184_0 : check priceData P184 703 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l184_1 : check priceData P184 703 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l184_2 : check priceData P184 703 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l184_3 : check priceData P184 703 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l184_4 : check priceData P184 703 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l184_5 : check priceData P184 703 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l184_6 : check priceData P184 703 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft184 : checked priceData P184 703 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l184_0,l184_1,l184_2,l184_3,l184_4,l184_5,l184_6,Bool.and_self]

private theorem r184_0 : check priceData P184 703 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r184_1 : check priceData P184 703 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r184_2 : check priceData P184 703 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r184_3 : check priceData P184 703 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r184_4 : check priceData P184 703 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r184_5 : check priceData P184 703 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r184_6 : check priceData P184 703 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight184 : checked priceData P184 703 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r184_0,r184_1,r184_2,r184_3,r184_4,r184_5,r184_6,Bool.and_self]

end Spencer.Empirical.A269956
