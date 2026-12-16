module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel007

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l063_0 : check priceData P063 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l063_1 : check priceData P063 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l063_2 : check priceData P063 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l063_3 : check priceData P063 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l063_4 : check priceData P063 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft063 : checked priceData P063 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l063_0,l063_1,l063_2,l063_3,l063_4,Bool.and_self]

private theorem r063_0 : check priceData P063 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r063_1 : check priceData P063 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r063_2 : check priceData P063 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r063_3 : check priceData P063 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r063_4 : check priceData P063 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight063 : checked priceData P063 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r063_0,r063_1,r063_2,r063_3,r063_4,Bool.and_self]

end Spencer.Empirical.A269956
