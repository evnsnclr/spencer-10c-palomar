module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel027

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l223_0 : check priceData P223 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l223_1 : check priceData P223 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l223_2 : check priceData P223 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft223 : checked priceData P223 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l223_0,l223_1,l223_2,Bool.and_self]

private theorem r223_0 : check priceData P223 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r223_1 : check priceData P223 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r223_2 : check priceData P223 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight223 : checked priceData P223 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r223_0,r223_1,r223_2,Bool.and_self]

end Spencer.Empirical.A269956
