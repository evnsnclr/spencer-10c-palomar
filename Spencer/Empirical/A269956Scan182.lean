module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel022

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l182_0 : check priceData P182 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l182_1 : check priceData P182 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l182_2 : check priceData P182 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft182 : checked priceData P182 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l182_0,l182_1,l182_2,Bool.and_self]

private theorem r182_0 : check priceData P182 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r182_1 : check priceData P182 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r182_2 : check priceData P182 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight182 : checked priceData P182 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r182_0,r182_1,r182_2,Bool.and_self]

end Spencer.Empirical.A269956
