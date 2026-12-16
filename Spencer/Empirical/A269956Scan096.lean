module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel012

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l096_0 : check priceData P096 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l096_1 : check priceData P096 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l096_2 : check priceData P096 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l096_3 : check priceData P096 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l096_4 : check priceData P096 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft096 : checked priceData P096 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l096_0,l096_1,l096_2,l096_3,l096_4,Bool.and_self]

private theorem r096_0 : check priceData P096 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r096_1 : check priceData P096 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r096_2 : check priceData P096 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r096_3 : check priceData P096 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r096_4 : check priceData P096 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight096 : checked priceData P096 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r096_0,r096_1,r096_2,r096_3,r096_4,Bool.and_self]

end Spencer.Empirical.A269956
