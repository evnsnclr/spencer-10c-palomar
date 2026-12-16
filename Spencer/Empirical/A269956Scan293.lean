module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel036

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l293_0 : check priceData P293 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l293_1 : check priceData P293 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l293_2 : check priceData P293 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l293_3 : check priceData P293 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft293 : checked priceData P293 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l293_0,l293_1,l293_2,l293_3,Bool.and_self]

private theorem r293_0 : check priceData P293 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r293_1 : check priceData P293 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r293_2 : check priceData P293 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r293_3 : check priceData P293 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight293 : checked priceData P293 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r293_0,r293_1,r293_2,r293_3,Bool.and_self]

end Spencer.Empirical.A269956
