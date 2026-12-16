module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel023

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l187_0 : check priceData P187 735 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l187_1 : check priceData P187 735 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l187_2 : check priceData P187 735 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l187_3 : check priceData P187 735 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l187_4 : check priceData P187 735 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l187_5 : check priceData P187 735 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l187_6 : check priceData P187 735 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft187 : checked priceData P187 735 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l187_0,l187_1,l187_2,l187_3,l187_4,l187_5,l187_6,Bool.and_self]

private theorem r187_0 : check priceData P187 735 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r187_1 : check priceData P187 735 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r187_2 : check priceData P187 735 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r187_3 : check priceData P187 735 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r187_4 : check priceData P187 735 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r187_5 : check priceData P187 735 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r187_6 : check priceData P187 735 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight187 : checked priceData P187 735 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r187_0,r187_1,r187_2,r187_3,r187_4,r187_5,r187_6,Bool.and_self]

end Spencer.Empirical.A269956
