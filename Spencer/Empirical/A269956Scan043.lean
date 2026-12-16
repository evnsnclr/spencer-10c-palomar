module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel005

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l043_0 : check priceData P043 735 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l043_1 : check priceData P043 735 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l043_2 : check priceData P043 735 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l043_3 : check priceData P043 735 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l043_4 : check priceData P043 735 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l043_5 : check priceData P043 735 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft043 : checked priceData P043 735 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l043_0,l043_1,l043_2,l043_3,l043_4,l043_5,Bool.and_self]

private theorem r043_0 : check priceData P043 735 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r043_1 : check priceData P043 735 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r043_2 : check priceData P043 735 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r043_3 : check priceData P043 735 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r043_4 : check priceData P043 735 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r043_5 : check priceData P043 735 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight043 : checked priceData P043 735 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r043_0,r043_1,r043_2,r043_3,r043_4,r043_5,Bool.and_self]

end Spencer.Empirical.A269956
