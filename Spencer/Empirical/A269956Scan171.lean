module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel021

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l171_0 : check priceData P171 799 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l171_1 : check priceData P171 799 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l171_2 : check priceData P171 799 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l171_3 : check priceData P171 799 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l171_4 : check priceData P171 799 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft171 : checked priceData P171 799 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l171_0,l171_1,l171_2,l171_3,l171_4,Bool.and_self]

private theorem r171_0 : check priceData P171 799 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r171_1 : check priceData P171 799 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r171_2 : check priceData P171 799 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r171_3 : check priceData P171 799 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r171_4 : check priceData P171 799 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight171 : checked priceData P171 799 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r171_0,r171_1,r171_2,r171_3,r171_4,Bool.and_self]

end Spencer.Empirical.A269956
