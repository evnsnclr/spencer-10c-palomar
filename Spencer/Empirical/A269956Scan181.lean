module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel022

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l181_0 : check priceData P181 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l181_1 : check priceData P181 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l181_2 : check priceData P181 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft181 : checked priceData P181 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l181_0,l181_1,l181_2,Bool.and_self]

private theorem r181_0 : check priceData P181 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r181_1 : check priceData P181 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r181_2 : check priceData P181 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight181 : checked priceData P181 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r181_0,r181_1,r181_2,Bool.and_self]

end Spencer.Empirical.A269956
