module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l162_0 : check priceData P162 607 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l162_1 : check priceData P162 607 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l162_2 : check priceData P162 607 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l162_3 : check priceData P162 607 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l162_4 : check priceData P162 607 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft162 : checked priceData P162 607 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l162_0,l162_1,l162_2,l162_3,l162_4,Bool.and_self]

private theorem r162_0 : check priceData P162 607 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r162_1 : check priceData P162 607 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r162_2 : check priceData P162 607 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r162_3 : check priceData P162 607 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r162_4 : check priceData P162 607 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight162 : checked priceData P162 607 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r162_0,r162_1,r162_2,r162_3,r162_4,Bool.and_self]

end Spencer.Empirical.A269956
