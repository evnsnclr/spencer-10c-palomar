module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel034

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l273_0 : check priceData P273 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l273_1 : check priceData P273 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l273_2 : check priceData P273 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l273_3 : check priceData P273 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft273 : checked priceData P273 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l273_0,l273_1,l273_2,l273_3,Bool.and_self]

private theorem r273_0 : check priceData P273 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r273_1 : check priceData P273 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r273_2 : check priceData P273 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r273_3 : check priceData P273 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight273 : checked priceData P273 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r273_0,r273_1,r273_2,r273_3,Bool.and_self]

end Spencer.Empirical.A269956
