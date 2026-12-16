module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel014

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l113_0 : check priceData P113 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l113_1 : check priceData P113 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l113_2 : check priceData P113 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l113_3 : check priceData P113 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l113_4 : check priceData P113 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft113 : checked priceData P113 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l113_0,l113_1,l113_2,l113_3,l113_4,Bool.and_self]

private theorem r113_0 : check priceData P113 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r113_1 : check priceData P113 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r113_2 : check priceData P113 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r113_3 : check priceData P113 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r113_4 : check priceData P113 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight113 : checked priceData P113 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r113_0,r113_1,r113_2,r113_3,r113_4,Bool.and_self]

end Spencer.Empirical.A269956
