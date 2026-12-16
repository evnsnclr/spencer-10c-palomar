module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel010

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l085_0 : check priceData P085 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l085_1 : check priceData P085 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l085_2 : check priceData P085 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l085_3 : check priceData P085 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l085_4 : check priceData P085 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft085 : checked priceData P085 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l085_0,l085_1,l085_2,l085_3,l085_4,Bool.and_self]

private theorem r085_0 : check priceData P085 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r085_1 : check priceData P085 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r085_2 : check priceData P085 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r085_3 : check priceData P085 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r085_4 : check priceData P085 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight085 : checked priceData P085 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r085_0,r085_1,r085_2,r085_3,r085_4,Bool.and_self]

end Spencer.Empirical.A269956
