module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel018

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l147_0 : check priceData P147 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l147_1 : check priceData P147 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l147_2 : check priceData P147 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l147_3 : check priceData P147 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l147_4 : check priceData P147 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft147 : checked priceData P147 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l147_0,l147_1,l147_2,l147_3,l147_4,Bool.and_self]

private theorem r147_0 : check priceData P147 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r147_1 : check priceData P147 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r147_2 : check priceData P147 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r147_3 : check priceData P147 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r147_4 : check priceData P147 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight147 : checked priceData P147 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r147_0,r147_1,r147_2,r147_3,r147_4,Bool.and_self]

end Spencer.Empirical.A269956
