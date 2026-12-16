module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel001

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l013_0 : check priceData P013 735 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l013_1 : check priceData P013 735 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l013_2 : check priceData P013 735 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l013_3 : check priceData P013 735 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l013_4 : check priceData P013 735 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l013_5 : check priceData P013 735 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft013 : checked priceData P013 735 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l013_0,l013_1,l013_2,l013_3,l013_4,l013_5,Bool.and_self]

private theorem r013_0 : check priceData P013 735 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r013_1 : check priceData P013 735 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r013_2 : check priceData P013 735 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r013_3 : check priceData P013 735 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r013_4 : check priceData P013 735 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r013_5 : check priceData P013 735 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight013 : checked priceData P013 735 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r013_0,r013_1,r013_2,r013_3,r013_4,r013_5,Bool.and_self]

end Spencer.Empirical.A269956
