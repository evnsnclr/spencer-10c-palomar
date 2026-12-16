module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel013

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l111_0 : check priceData P111 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l111_1 : check priceData P111 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l111_2 : check priceData P111 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l111_3 : check priceData P111 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l111_4 : check priceData P111 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft111 : checked priceData P111 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l111_0,l111_1,l111_2,l111_3,l111_4,Bool.and_self]

private theorem r111_0 : check priceData P111 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r111_1 : check priceData P111 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r111_2 : check priceData P111 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r111_3 : check priceData P111 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r111_4 : check priceData P111 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight111 : checked priceData P111 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r111_0,r111_1,r111_2,r111_3,r111_4,Bool.and_self]

end Spencer.Empirical.A269956
