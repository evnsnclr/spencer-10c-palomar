module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel026

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l209_0 : check priceData P209 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l209_1 : check priceData P209 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l209_2 : check priceData P209 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft209 : checked priceData P209 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l209_0,l209_1,l209_2,Bool.and_self]

private theorem r209_0 : check priceData P209 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r209_1 : check priceData P209 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r209_2 : check priceData P209 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight209 : checked priceData P209 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r209_0,r209_1,r209_2,Bool.and_self]

end Spencer.Empirical.A269956
