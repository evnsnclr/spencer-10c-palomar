module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel014

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l114_0 : check priceData P114 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l114_1 : check priceData P114 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l114_2 : check priceData P114 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l114_3 : check priceData P114 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l114_4 : check priceData P114 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft114 : checked priceData P114 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l114_0,l114_1,l114_2,l114_3,l114_4,Bool.and_self]

private theorem r114_0 : check priceData P114 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r114_1 : check priceData P114 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r114_2 : check priceData P114 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r114_3 : check priceData P114 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r114_4 : check priceData P114 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight114 : checked priceData P114 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r114_0,r114_1,r114_2,r114_3,r114_4,Bool.and_self]

end Spencer.Empirical.A269956
