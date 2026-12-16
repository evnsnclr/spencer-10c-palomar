module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel025

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l206_0 : check priceData P206 607 23 14 12 .left .left 2 0 = true := by decide +kernel
private theorem l206_1 : check priceData P206 607 23 14 12 .left .left 2 1 = true := by decide +kernel

theorem checkedLeft206 : checked priceData P206 607 23 14 12 .left .left 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    l206_0,l206_1,Bool.and_self]

private theorem r206_0 : check priceData P206 607 23 14 12 .right .plain 2 0 = true := by decide +kernel
private theorem r206_1 : check priceData P206 607 23 14 12 .right .plain 2 1 = true := by decide +kernel

theorem checkedRight206 : checked priceData P206 607 23 14 12 .right .plain 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    r206_0,r206_1,Bool.and_self]

end Spencer.Empirical.A269956
