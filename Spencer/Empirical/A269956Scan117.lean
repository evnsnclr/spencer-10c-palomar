module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel014

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l117_0 : check priceData P117 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l117_1 : check priceData P117 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l117_2 : check priceData P117 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft117 : checked priceData P117 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l117_0,l117_1,l117_2,Bool.and_self]

private theorem r117_0 : check priceData P117 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r117_1 : check priceData P117 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r117_2 : check priceData P117 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight117 : checked priceData P117 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r117_0,r117_1,r117_2,Bool.and_self]

end Spencer.Empirical.A269956
