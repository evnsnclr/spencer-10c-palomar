module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel035

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l281_0 : check priceData P281 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l281_1 : check priceData P281 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l281_2 : check priceData P281 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l281_3 : check priceData P281 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft281 : checked priceData P281 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l281_0,l281_1,l281_2,l281_3,Bool.and_self]

private theorem r281_0 : check priceData P281 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r281_1 : check priceData P281 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r281_2 : check priceData P281 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r281_3 : check priceData P281 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight281 : checked priceData P281 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r281_0,r281_1,r281_2,r281_3,Bool.and_self]

end Spencer.Empirical.A269956
