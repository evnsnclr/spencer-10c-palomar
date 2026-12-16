module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel027

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l222_0 : check priceData P222 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l222_1 : check priceData P222 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l222_2 : check priceData P222 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft222 : checked priceData P222 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l222_0,l222_1,l222_2,Bool.and_self]

private theorem r222_0 : check priceData P222 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r222_1 : check priceData P222 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r222_2 : check priceData P222 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight222 : checked priceData P222 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r222_0,r222_1,r222_2,Bool.and_self]

end Spencer.Empirical.A269956
