module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel018

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l146_0 : check priceData P146 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l146_1 : check priceData P146 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l146_2 : check priceData P146 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l146_3 : check priceData P146 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l146_4 : check priceData P146 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft146 : checked priceData P146 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l146_0,l146_1,l146_2,l146_3,l146_4,Bool.and_self]

private theorem r146_0 : check priceData P146 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r146_1 : check priceData P146 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r146_2 : check priceData P146 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r146_3 : check priceData P146 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r146_4 : check priceData P146 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight146 : checked priceData P146 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r146_0,r146_1,r146_2,r146_3,r146_4,Bool.and_self]

end Spencer.Empirical.A269956
