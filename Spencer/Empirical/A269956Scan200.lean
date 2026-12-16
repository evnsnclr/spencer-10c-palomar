module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel025

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l200_0 : check priceData P200 735 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l200_1 : check priceData P200 735 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l200_2 : check priceData P200 735 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l200_3 : check priceData P200 735 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l200_4 : check priceData P200 735 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l200_5 : check priceData P200 735 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l200_6 : check priceData P200 735 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft200 : checked priceData P200 735 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l200_0,l200_1,l200_2,l200_3,l200_4,l200_5,l200_6,Bool.and_self]

private theorem r200_0 : check priceData P200 735 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r200_1 : check priceData P200 735 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r200_2 : check priceData P200 735 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r200_3 : check priceData P200 735 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r200_4 : check priceData P200 735 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r200_5 : check priceData P200 735 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r200_6 : check priceData P200 735 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight200 : checked priceData P200 735 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r200_0,r200_1,r200_2,r200_3,r200_4,r200_5,r200_6,Bool.and_self]

end Spencer.Empirical.A269956
