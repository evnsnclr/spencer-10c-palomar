module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel018

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l151_0 : check priceData P151 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l151_1 : check priceData P151 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l151_2 : check priceData P151 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l151_3 : check priceData P151 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l151_4 : check priceData P151 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft151 : checked priceData P151 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l151_0,l151_1,l151_2,l151_3,l151_4,Bool.and_self]

private theorem r151_0 : check priceData P151 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r151_1 : check priceData P151 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r151_2 : check priceData P151 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r151_3 : check priceData P151 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r151_4 : check priceData P151 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight151 : checked priceData P151 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r151_0,r151_1,r151_2,r151_3,r151_4,Bool.and_self]

end Spencer.Empirical.A269956
