module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel003

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l027_0 : check priceData P027 767 23 15 12 .left .left 8 0 = true := by decide +kernel
private theorem l027_1 : check priceData P027 767 23 15 12 .left .left 8 1 = true := by decide +kernel
private theorem l027_2 : check priceData P027 767 23 15 12 .left .left 8 2 = true := by decide +kernel
private theorem l027_3 : check priceData P027 767 23 15 12 .left .left 8 3 = true := by decide +kernel
private theorem l027_4 : check priceData P027 767 23 15 12 .left .left 8 4 = true := by decide +kernel
private theorem l027_5 : check priceData P027 767 23 15 12 .left .left 8 5 = true := by decide +kernel
private theorem l027_6 : check priceData P027 767 23 15 12 .left .left 8 6 = true := by decide +kernel
private theorem l027_7 : check priceData P027 767 23 15 12 .left .left 8 7 = true := by decide +kernel

theorem checkedLeft027 : checked priceData P027 767 23 15 12 .left .left 8 = true := by
  simp only [checked,show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,List.all_cons,List.all_nil,
    l027_0,l027_1,l027_2,l027_3,l027_4,l027_5,l027_6,l027_7,Bool.and_self]

private theorem r027_0 : check priceData P027 767 23 15 12 .right .plain 8 0 = true := by decide +kernel
private theorem r027_1 : check priceData P027 767 23 15 12 .right .plain 8 1 = true := by decide +kernel
private theorem r027_2 : check priceData P027 767 23 15 12 .right .plain 8 2 = true := by decide +kernel
private theorem r027_3 : check priceData P027 767 23 15 12 .right .plain 8 3 = true := by decide +kernel
private theorem r027_4 : check priceData P027 767 23 15 12 .right .plain 8 4 = true := by decide +kernel
private theorem r027_5 : check priceData P027 767 23 15 12 .right .plain 8 5 = true := by decide +kernel
private theorem r027_6 : check priceData P027 767 23 15 12 .right .plain 8 6 = true := by decide +kernel
private theorem r027_7 : check priceData P027 767 23 15 12 .right .plain 8 7 = true := by decide +kernel

theorem checkedRight027 : checked priceData P027 767 23 15 12 .right .plain 8 = true := by
  simp only [checked,show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,List.all_cons,List.all_nil,
    r027_0,r027_1,r027_2,r027_3,r027_4,r027_5,r027_6,r027_7,Bool.and_self]

end Spencer.Empirical.A269956
