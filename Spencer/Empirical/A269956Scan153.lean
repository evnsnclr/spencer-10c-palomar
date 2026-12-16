module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel019

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l153_0 : check priceData P153 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l153_1 : check priceData P153 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l153_2 : check priceData P153 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l153_3 : check priceData P153 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l153_4 : check priceData P153 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft153 : checked priceData P153 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l153_0,l153_1,l153_2,l153_3,l153_4,Bool.and_self]

private theorem r153_0 : check priceData P153 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r153_1 : check priceData P153 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r153_2 : check priceData P153 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r153_3 : check priceData P153 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r153_4 : check priceData P153 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight153 : checked priceData P153 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r153_0,r153_1,r153_2,r153_3,r153_4,Bool.and_self]

end Spencer.Empirical.A269956
