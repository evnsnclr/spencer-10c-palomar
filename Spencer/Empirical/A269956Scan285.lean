module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel035

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l285_0 : check priceData P285 767 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l285_1 : check priceData P285 767 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l285_2 : check priceData P285 767 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l285_3 : check priceData P285 767 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft285 : checked priceData P285 767 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l285_0,l285_1,l285_2,l285_3,Bool.and_self]

private theorem r285_0 : check priceData P285 767 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r285_1 : check priceData P285 767 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r285_2 : check priceData P285 767 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r285_3 : check priceData P285 767 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight285 : checked priceData P285 767 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r285_0,r285_1,r285_2,r285_3,Bool.and_self]

end Spencer.Empirical.A269956
