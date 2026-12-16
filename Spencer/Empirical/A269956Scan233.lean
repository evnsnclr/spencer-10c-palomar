module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel029

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l233_0 : check priceData P233 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l233_1 : check priceData P233 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l233_2 : check priceData P233 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft233 : checked priceData P233 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l233_0,l233_1,l233_2,Bool.and_self]

private theorem r233_0 : check priceData P233 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r233_1 : check priceData P233 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r233_2 : check priceData P233 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight233 : checked priceData P233 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r233_0,r233_1,r233_2,Bool.and_self]

end Spencer.Empirical.A269956
