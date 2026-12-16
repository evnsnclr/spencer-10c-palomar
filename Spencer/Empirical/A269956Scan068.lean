module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel008

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l068_0 : check priceData P068 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l068_1 : check priceData P068 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l068_2 : check priceData P068 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l068_3 : check priceData P068 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l068_4 : check priceData P068 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft068 : checked priceData P068 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l068_0,l068_1,l068_2,l068_3,l068_4,Bool.and_self]

private theorem r068_0 : check priceData P068 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r068_1 : check priceData P068 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r068_2 : check priceData P068 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r068_3 : check priceData P068 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r068_4 : check priceData P068 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight068 : checked priceData P068 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r068_0,r068_1,r068_2,r068_3,r068_4,Bool.and_self]

end Spencer.Empirical.A269956
