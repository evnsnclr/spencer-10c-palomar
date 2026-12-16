module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel009

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l075_0 : check priceData P075 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l075_1 : check priceData P075 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l075_2 : check priceData P075 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft075 : checked priceData P075 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l075_0,l075_1,l075_2,Bool.and_self]

private theorem r075_0 : check priceData P075 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r075_1 : check priceData P075 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r075_2 : check priceData P075 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight075 : checked priceData P075 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r075_0,r075_1,r075_2,Bool.and_self]

end Spencer.Empirical.A269956
