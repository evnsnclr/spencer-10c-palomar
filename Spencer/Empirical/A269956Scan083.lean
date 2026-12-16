module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel010

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l083_0 : check priceData P083 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l083_1 : check priceData P083 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l083_2 : check priceData P083 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l083_3 : check priceData P083 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l083_4 : check priceData P083 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft083 : checked priceData P083 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l083_0,l083_1,l083_2,l083_3,l083_4,Bool.and_self]

private theorem r083_0 : check priceData P083 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r083_1 : check priceData P083 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r083_2 : check priceData P083 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r083_3 : check priceData P083 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r083_4 : check priceData P083 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight083 : checked priceData P083 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r083_0,r083_1,r083_2,r083_3,r083_4,Bool.and_self]

end Spencer.Empirical.A269956
