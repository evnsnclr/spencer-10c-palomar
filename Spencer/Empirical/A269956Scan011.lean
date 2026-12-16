module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel001

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l011_0 : check priceData P011 735 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l011_1 : check priceData P011 735 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l011_2 : check priceData P011 735 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l011_3 : check priceData P011 735 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l011_4 : check priceData P011 735 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l011_5 : check priceData P011 735 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft011 : checked priceData P011 735 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l011_0,l011_1,l011_2,l011_3,l011_4,l011_5,Bool.and_self]

private theorem r011_0 : check priceData P011 735 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r011_1 : check priceData P011 735 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r011_2 : check priceData P011 735 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r011_3 : check priceData P011 735 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r011_4 : check priceData P011 735 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r011_5 : check priceData P011 735 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight011 : checked priceData P011 735 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r011_0,r011_1,r011_2,r011_3,r011_4,r011_5,Bool.and_self]

end Spencer.Empirical.A269956
