module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l167_0 : check priceData P167 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l167_1 : check priceData P167 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l167_2 : check priceData P167 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft167 : checked priceData P167 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l167_0,l167_1,l167_2,Bool.and_self]

private theorem r167_0 : check priceData P167 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r167_1 : check priceData P167 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r167_2 : check priceData P167 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight167 : checked priceData P167 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r167_0,r167_1,r167_2,Bool.and_self]

end Spencer.Empirical.A269956
