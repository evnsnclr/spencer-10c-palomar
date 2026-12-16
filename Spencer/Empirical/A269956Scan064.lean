module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel008

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l064_0 : check priceData P064 767 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l064_1 : check priceData P064 767 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l064_2 : check priceData P064 767 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l064_3 : check priceData P064 767 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l064_4 : check priceData P064 767 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l064_5 : check priceData P064 767 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l064_6 : check priceData P064 767 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft064 : checked priceData P064 767 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l064_0,l064_1,l064_2,l064_3,l064_4,l064_5,l064_6,Bool.and_self]

private theorem r064_0 : check priceData P064 767 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r064_1 : check priceData P064 767 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r064_2 : check priceData P064 767 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r064_3 : check priceData P064 767 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r064_4 : check priceData P064 767 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r064_5 : check priceData P064 767 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r064_6 : check priceData P064 767 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight064 : checked priceData P064 767 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r064_0,r064_1,r064_2,r064_3,r064_4,r064_5,r064_6,Bool.and_self]

end Spencer.Empirical.A269956
