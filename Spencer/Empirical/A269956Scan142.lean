module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel017

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l142_0 : check priceData P142 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l142_1 : check priceData P142 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l142_2 : check priceData P142 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l142_3 : check priceData P142 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l142_4 : check priceData P142 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft142 : checked priceData P142 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l142_0,l142_1,l142_2,l142_3,l142_4,Bool.and_self]

private theorem r142_0 : check priceData P142 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r142_1 : check priceData P142 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r142_2 : check priceData P142 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r142_3 : check priceData P142 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r142_4 : check priceData P142 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight142 : checked priceData P142 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r142_0,r142_1,r142_2,r142_3,r142_4,Bool.and_self]

end Spencer.Empirical.A269956
