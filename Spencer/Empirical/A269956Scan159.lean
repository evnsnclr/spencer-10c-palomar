module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel019

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l159_0 : check priceData P159 607 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l159_1 : check priceData P159 607 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l159_2 : check priceData P159 607 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft159 : checked priceData P159 607 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l159_0,l159_1,l159_2,Bool.and_self]

private theorem r159_0 : check priceData P159 607 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r159_1 : check priceData P159 607 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r159_2 : check priceData P159 607 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight159 : checked priceData P159 607 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r159_0,r159_1,r159_2,Bool.and_self]

end Spencer.Empirical.A269956
