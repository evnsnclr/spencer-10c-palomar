module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel017

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l143_0 : check priceData P143 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l143_1 : check priceData P143 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l143_2 : check priceData P143 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft143 : checked priceData P143 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l143_0,l143_1,l143_2,Bool.and_self]

private theorem r143_0 : check priceData P143 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r143_1 : check priceData P143 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r143_2 : check priceData P143 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight143 : checked priceData P143 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r143_0,r143_1,r143_2,Bool.and_self]

end Spencer.Empirical.A269956
