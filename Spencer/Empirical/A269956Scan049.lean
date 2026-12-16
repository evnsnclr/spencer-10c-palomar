module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel006

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l049_0 : check priceData P049 735 23 16 12 .left .left 9 0 = true := by decide +kernel
private theorem l049_1 : check priceData P049 735 23 16 12 .left .left 9 1 = true := by decide +kernel
private theorem l049_2 : check priceData P049 735 23 16 12 .left .left 9 2 = true := by decide +kernel
private theorem l049_3 : check priceData P049 735 23 16 12 .left .left 9 3 = true := by decide +kernel
private theorem l049_4 : check priceData P049 735 23 16 12 .left .left 9 4 = true := by decide +kernel
private theorem l049_5 : check priceData P049 735 23 16 12 .left .left 9 5 = true := by decide +kernel
private theorem l049_6 : check priceData P049 735 23 16 12 .left .left 9 6 = true := by decide +kernel
private theorem l049_7 : check priceData P049 735 23 16 12 .left .left 9 7 = true := by decide +kernel
private theorem l049_8 : check priceData P049 735 23 16 12 .left .left 9 8 = true := by decide +kernel

theorem checkedLeft049 : checked priceData P049 735 23 16 12 .left .left 9 = true := by
  simp only [checked,show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide,List.all_cons,List.all_nil,
    l049_0,l049_1,l049_2,l049_3,l049_4,l049_5,l049_6,l049_7,l049_8,Bool.and_self]

private theorem r049_0 : check priceData P049 735 23 16 12 .right .plain 9 0 = true := by decide +kernel
private theorem r049_1 : check priceData P049 735 23 16 12 .right .plain 9 1 = true := by decide +kernel
private theorem r049_2 : check priceData P049 735 23 16 12 .right .plain 9 2 = true := by decide +kernel
private theorem r049_3 : check priceData P049 735 23 16 12 .right .plain 9 3 = true := by decide +kernel
private theorem r049_4 : check priceData P049 735 23 16 12 .right .plain 9 4 = true := by decide +kernel
private theorem r049_5 : check priceData P049 735 23 16 12 .right .plain 9 5 = true := by decide +kernel
private theorem r049_6 : check priceData P049 735 23 16 12 .right .plain 9 6 = true := by decide +kernel
private theorem r049_7 : check priceData P049 735 23 16 12 .right .plain 9 7 = true := by decide +kernel
private theorem r049_8 : check priceData P049 735 23 16 12 .right .plain 9 8 = true := by decide +kernel

theorem checkedRight049 : checked priceData P049 735 23 16 12 .right .plain 9 = true := by
  simp only [checked,show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide,List.all_cons,List.all_nil,
    r049_0,r049_1,r049_2,r049_3,r049_4,r049_5,r049_6,r049_7,r049_8,Bool.and_self]

end Spencer.Empirical.A269956
