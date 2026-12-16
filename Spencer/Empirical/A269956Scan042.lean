module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel005

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l042_0 : check priceData P042 735 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l042_1 : check priceData P042 735 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l042_2 : check priceData P042 735 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l042_3 : check priceData P042 735 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l042_4 : check priceData P042 735 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l042_5 : check priceData P042 735 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft042 : checked priceData P042 735 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l042_0,l042_1,l042_2,l042_3,l042_4,l042_5,Bool.and_self]

private theorem r042_0 : check priceData P042 735 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r042_1 : check priceData P042 735 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r042_2 : check priceData P042 735 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r042_3 : check priceData P042 735 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r042_4 : check priceData P042 735 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r042_5 : check priceData P042 735 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight042 : checked priceData P042 735 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r042_0,r042_1,r042_2,r042_3,r042_4,r042_5,Bool.and_self]

end Spencer.Empirical.A269956
