module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel026

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l213_0 : check priceData P213 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l213_1 : check priceData P213 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l213_2 : check priceData P213 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft213 : checked priceData P213 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l213_0,l213_1,l213_2,Bool.and_self]

private theorem r213_0 : check priceData P213 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r213_1 : check priceData P213 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r213_2 : check priceData P213 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight213 : checked priceData P213 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r213_0,r213_1,r213_2,Bool.and_self]

end Spencer.Empirical.A269956
