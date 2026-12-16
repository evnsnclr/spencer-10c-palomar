module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel002

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l016_0 : check priceData P016 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l016_1 : check priceData P016 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l016_2 : check priceData P016 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft016 : checked priceData P016 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l016_0,l016_1,l016_2,Bool.and_self]

private theorem r016_0 : check priceData P016 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r016_1 : check priceData P016 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r016_2 : check priceData P016 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight016 : checked priceData P016 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r016_0,r016_1,r016_2,Bool.and_self]

end Spencer.Empirical.A269956
