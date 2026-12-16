module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel023

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l190_0 : check priceData P190 607 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l190_1 : check priceData P190 607 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l190_2 : check priceData P190 607 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft190 : checked priceData P190 607 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l190_0,l190_1,l190_2,Bool.and_self]

private theorem r190_0 : check priceData P190 607 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r190_1 : check priceData P190 607 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r190_2 : check priceData P190 607 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight190 : checked priceData P190 607 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r190_0,r190_1,r190_2,Bool.and_self]

end Spencer.Empirical.A269956
