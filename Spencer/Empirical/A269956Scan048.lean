module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel006

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l048_0 : check priceData P048 607 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l048_1 : check priceData P048 607 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l048_2 : check priceData P048 607 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l048_3 : check priceData P048 607 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l048_4 : check priceData P048 607 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft048 : checked priceData P048 607 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l048_0,l048_1,l048_2,l048_3,l048_4,Bool.and_self]

private theorem r048_0 : check priceData P048 607 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r048_1 : check priceData P048 607 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r048_2 : check priceData P048 607 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r048_3 : check priceData P048 607 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r048_4 : check priceData P048 607 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight048 : checked priceData P048 607 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r048_0,r048_1,r048_2,r048_3,r048_4,Bool.and_self]

end Spencer.Empirical.A269956
