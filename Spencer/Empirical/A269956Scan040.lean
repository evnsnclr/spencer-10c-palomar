module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel005

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l040_0 : check priceData P040 735 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l040_1 : check priceData P040 735 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l040_2 : check priceData P040 735 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l040_3 : check priceData P040 735 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l040_4 : check priceData P040 735 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l040_5 : check priceData P040 735 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l040_6 : check priceData P040 735 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft040 : checked priceData P040 735 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l040_0,l040_1,l040_2,l040_3,l040_4,l040_5,l040_6,Bool.and_self]

private theorem r040_0 : check priceData P040 735 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r040_1 : check priceData P040 735 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r040_2 : check priceData P040 735 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r040_3 : check priceData P040 735 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r040_4 : check priceData P040 735 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r040_5 : check priceData P040 735 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r040_6 : check priceData P040 735 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight040 : checked priceData P040 735 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r040_0,r040_1,r040_2,r040_3,r040_4,r040_5,r040_6,Bool.and_self]

end Spencer.Empirical.A269956
