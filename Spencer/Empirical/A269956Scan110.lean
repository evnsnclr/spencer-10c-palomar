module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel013

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l110_0 : check priceData P110 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l110_1 : check priceData P110 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l110_2 : check priceData P110 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l110_3 : check priceData P110 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l110_4 : check priceData P110 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft110 : checked priceData P110 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l110_0,l110_1,l110_2,l110_3,l110_4,Bool.and_self]

private theorem r110_0 : check priceData P110 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r110_1 : check priceData P110 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r110_2 : check priceData P110 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r110_3 : check priceData P110 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r110_4 : check priceData P110 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight110 : checked priceData P110 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r110_0,r110_1,r110_2,r110_3,r110_4,Bool.and_self]

end Spencer.Empirical.A269956
