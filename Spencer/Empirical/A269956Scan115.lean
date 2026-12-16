module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel014

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l115_0 : check priceData P115 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l115_1 : check priceData P115 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l115_2 : check priceData P115 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l115_3 : check priceData P115 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l115_4 : check priceData P115 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft115 : checked priceData P115 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l115_0,l115_1,l115_2,l115_3,l115_4,Bool.and_self]

private theorem r115_0 : check priceData P115 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r115_1 : check priceData P115 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r115_2 : check priceData P115 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r115_3 : check priceData P115 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r115_4 : check priceData P115 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight115 : checked priceData P115 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r115_0,r115_1,r115_2,r115_3,r115_4,Bool.and_self]

end Spencer.Empirical.A269956
