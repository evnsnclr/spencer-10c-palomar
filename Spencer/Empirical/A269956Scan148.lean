module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel018

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l148_0 : check priceData P148 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l148_1 : check priceData P148 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l148_2 : check priceData P148 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l148_3 : check priceData P148 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l148_4 : check priceData P148 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft148 : checked priceData P148 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l148_0,l148_1,l148_2,l148_3,l148_4,Bool.and_self]

private theorem r148_0 : check priceData P148 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r148_1 : check priceData P148 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r148_2 : check priceData P148 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r148_3 : check priceData P148 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r148_4 : check priceData P148 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight148 : checked priceData P148 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r148_0,r148_1,r148_2,r148_3,r148_4,Bool.and_self]

end Spencer.Empirical.A269956
