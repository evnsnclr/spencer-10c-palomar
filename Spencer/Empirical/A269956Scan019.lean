module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel002

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l019_0 : check priceData P019 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l019_1 : check priceData P019 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l019_2 : check priceData P019 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l019_3 : check priceData P019 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l019_4 : check priceData P019 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft019 : checked priceData P019 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l019_0,l019_1,l019_2,l019_3,l019_4,Bool.and_self]

private theorem r019_0 : check priceData P019 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r019_1 : check priceData P019 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r019_2 : check priceData P019 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r019_3 : check priceData P019 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r019_4 : check priceData P019 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight019 : checked priceData P019 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r019_0,r019_1,r019_2,r019_3,r019_4,Bool.and_self]

end Spencer.Empirical.A269956
