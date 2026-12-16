module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel030

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l247_0 : check priceData P247 735 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l247_1 : check priceData P247 735 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l247_2 : check priceData P247 735 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft247 : checked priceData P247 735 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l247_0,l247_1,l247_2,Bool.and_self]

private theorem r247_0 : check priceData P247 735 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r247_1 : check priceData P247 735 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r247_2 : check priceData P247 735 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight247 : checked priceData P247 735 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r247_0,r247_1,r247_2,Bool.and_self]

end Spencer.Empirical.A269956
