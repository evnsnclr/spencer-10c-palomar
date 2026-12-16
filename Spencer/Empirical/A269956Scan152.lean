module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel019

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l152_0 : check priceData P152 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l152_1 : check priceData P152 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l152_2 : check priceData P152 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l152_3 : check priceData P152 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l152_4 : check priceData P152 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft152 : checked priceData P152 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l152_0,l152_1,l152_2,l152_3,l152_4,Bool.and_self]

private theorem r152_0 : check priceData P152 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r152_1 : check priceData P152 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r152_2 : check priceData P152 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r152_3 : check priceData P152 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r152_4 : check priceData P152 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight152 : checked priceData P152 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r152_0,r152_1,r152_2,r152_3,r152_4,Bool.and_self]

end Spencer.Empirical.A269956
