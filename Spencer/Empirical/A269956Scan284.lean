module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel035

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l284_0 : check priceData P284 703 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l284_1 : check priceData P284 703 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l284_2 : check priceData P284 703 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l284_3 : check priceData P284 703 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft284 : checked priceData P284 703 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l284_0,l284_1,l284_2,l284_3,Bool.and_self]

private theorem r284_0 : check priceData P284 703 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r284_1 : check priceData P284 703 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r284_2 : check priceData P284 703 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r284_3 : check priceData P284 703 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight284 : checked priceData P284 703 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r284_0,r284_1,r284_2,r284_3,Bool.and_self]

end Spencer.Empirical.A269956
