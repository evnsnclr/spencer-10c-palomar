module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel026

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l211_0 : check priceData P211 607 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l211_1 : check priceData P211 607 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l211_2 : check priceData P211 607 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft211 : checked priceData P211 607 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l211_0,l211_1,l211_2,Bool.and_self]

private theorem r211_0 : check priceData P211 607 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r211_1 : check priceData P211 607 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r211_2 : check priceData P211 607 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight211 : checked priceData P211 607 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r211_0,r211_1,r211_2,Bool.and_self]

end Spencer.Empirical.A269956
