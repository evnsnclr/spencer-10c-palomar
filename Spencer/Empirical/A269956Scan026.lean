module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel003

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l026_0 : check priceData P026 735 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l026_1 : check priceData P026 735 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l026_2 : check priceData P026 735 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l026_3 : check priceData P026 735 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l026_4 : check priceData P026 735 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l026_5 : check priceData P026 735 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft026 : checked priceData P026 735 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l026_0,l026_1,l026_2,l026_3,l026_4,l026_5,Bool.and_self]

private theorem r026_0 : check priceData P026 735 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r026_1 : check priceData P026 735 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r026_2 : check priceData P026 735 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r026_3 : check priceData P026 735 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r026_4 : check priceData P026 735 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r026_5 : check priceData P026 735 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight026 : checked priceData P026 735 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r026_0,r026_1,r026_2,r026_3,r026_4,r026_5,Bool.and_self]

end Spencer.Empirical.A269956
