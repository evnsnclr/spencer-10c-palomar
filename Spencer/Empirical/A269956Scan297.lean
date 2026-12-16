module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel037

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l297_0 : check priceData P297 767 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l297_1 : check priceData P297 767 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l297_2 : check priceData P297 767 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l297_3 : check priceData P297 767 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft297 : checked priceData P297 767 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l297_0,l297_1,l297_2,l297_3,Bool.and_self]

private theorem r297_0 : check priceData P297 767 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r297_1 : check priceData P297 767 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r297_2 : check priceData P297 767 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r297_3 : check priceData P297 767 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight297 : checked priceData P297 767 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r297_0,r297_1,r297_2,r297_3,Bool.and_self]

end Spencer.Empirical.A269956
