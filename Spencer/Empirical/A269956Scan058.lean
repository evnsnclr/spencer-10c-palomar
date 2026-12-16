module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel007

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l058_0 : check priceData P058 671 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l058_1 : check priceData P058 671 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l058_2 : check priceData P058 671 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l058_3 : check priceData P058 671 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l058_4 : check priceData P058 671 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l058_5 : check priceData P058 671 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft058 : checked priceData P058 671 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l058_0,l058_1,l058_2,l058_3,l058_4,l058_5,Bool.and_self]

private theorem r058_0 : check priceData P058 671 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r058_1 : check priceData P058 671 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r058_2 : check priceData P058 671 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r058_3 : check priceData P058 671 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r058_4 : check priceData P058 671 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r058_5 : check priceData P058 671 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight058 : checked priceData P058 671 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r058_0,r058_1,r058_2,r058_3,r058_4,r058_5,Bool.and_self]

end Spencer.Empirical.A269956
