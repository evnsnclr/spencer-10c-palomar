module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel008

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l065_0 : check priceData P065 735 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l065_1 : check priceData P065 735 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l065_2 : check priceData P065 735 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l065_3 : check priceData P065 735 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l065_4 : check priceData P065 735 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l065_5 : check priceData P065 735 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l065_6 : check priceData P065 735 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft065 : checked priceData P065 735 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l065_0,l065_1,l065_2,l065_3,l065_4,l065_5,l065_6,Bool.and_self]

private theorem r065_0 : check priceData P065 735 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r065_1 : check priceData P065 735 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r065_2 : check priceData P065 735 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r065_3 : check priceData P065 735 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r065_4 : check priceData P065 735 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r065_5 : check priceData P065 735 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r065_6 : check priceData P065 735 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight065 : checked priceData P065 735 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r065_0,r065_1,r065_2,r065_3,r065_4,r065_5,r065_6,Bool.and_self]

end Spencer.Empirical.A269956
