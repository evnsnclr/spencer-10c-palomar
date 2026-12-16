module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel024

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l199_0 : check priceData P199 703 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l199_1 : check priceData P199 703 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l199_2 : check priceData P199 703 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l199_3 : check priceData P199 703 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l199_4 : check priceData P199 703 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l199_5 : check priceData P199 703 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l199_6 : check priceData P199 703 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft199 : checked priceData P199 703 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l199_0,l199_1,l199_2,l199_3,l199_4,l199_5,l199_6,Bool.and_self]

private theorem r199_0 : check priceData P199 703 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r199_1 : check priceData P199 703 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r199_2 : check priceData P199 703 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r199_3 : check priceData P199 703 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r199_4 : check priceData P199 703 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r199_5 : check priceData P199 703 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r199_6 : check priceData P199 703 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight199 : checked priceData P199 703 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r199_0,r199_1,r199_2,r199_3,r199_4,r199_5,r199_6,Bool.and_self]

end Spencer.Empirical.A269956
