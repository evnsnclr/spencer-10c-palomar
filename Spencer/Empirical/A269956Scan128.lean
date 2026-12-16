module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel016

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l128_0 : check priceData P128 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l128_1 : check priceData P128 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l128_2 : check priceData P128 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l128_3 : check priceData P128 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l128_4 : check priceData P128 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft128 : checked priceData P128 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l128_0,l128_1,l128_2,l128_3,l128_4,Bool.and_self]

private theorem r128_0 : check priceData P128 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r128_1 : check priceData P128 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r128_2 : check priceData P128 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r128_3 : check priceData P128 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r128_4 : check priceData P128 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight128 : checked priceData P128 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r128_0,r128_1,r128_2,r128_3,r128_4,Bool.and_self]

end Spencer.Empirical.A269956
