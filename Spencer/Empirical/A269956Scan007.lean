module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel000

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l007_0 : check priceData P007 735 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l007_1 : check priceData P007 735 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l007_2 : check priceData P007 735 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l007_3 : check priceData P007 735 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l007_4 : check priceData P007 735 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l007_5 : check priceData P007 735 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l007_6 : check priceData P007 735 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft007 : checked priceData P007 735 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l007_0,l007_1,l007_2,l007_3,l007_4,l007_5,l007_6,Bool.and_self]

private theorem r007_0 : check priceData P007 735 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r007_1 : check priceData P007 735 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r007_2 : check priceData P007 735 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r007_3 : check priceData P007 735 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r007_4 : check priceData P007 735 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r007_5 : check priceData P007 735 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r007_6 : check priceData P007 735 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight007 : checked priceData P007 735 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r007_0,r007_1,r007_2,r007_3,r007_4,r007_5,r007_6,Bool.and_self]

end Spencer.Empirical.A269956
