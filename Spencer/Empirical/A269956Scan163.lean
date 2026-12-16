module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l163_0 : check priceData P163 607 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l163_1 : check priceData P163 607 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l163_2 : check priceData P163 607 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft163 : checked priceData P163 607 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l163_0,l163_1,l163_2,Bool.and_self]

private theorem r163_0 : check priceData P163 607 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r163_1 : check priceData P163 607 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r163_2 : check priceData P163 607 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight163 : checked priceData P163 607 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r163_0,r163_1,r163_2,Bool.and_self]

end Spencer.Empirical.A269956
