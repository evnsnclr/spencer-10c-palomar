module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel021

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l172_0 : check priceData P172 767 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l172_1 : check priceData P172 767 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l172_2 : check priceData P172 767 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l172_3 : check priceData P172 767 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l172_4 : check priceData P172 767 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft172 : checked priceData P172 767 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l172_0,l172_1,l172_2,l172_3,l172_4,Bool.and_self]

private theorem r172_0 : check priceData P172 767 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r172_1 : check priceData P172 767 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r172_2 : check priceData P172 767 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r172_3 : check priceData P172 767 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r172_4 : check priceData P172 767 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight172 : checked priceData P172 767 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r172_0,r172_1,r172_2,r172_3,r172_4,Bool.and_self]

end Spencer.Empirical.A269956
