module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel027

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l216_0 : check priceData P216 735 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l216_1 : check priceData P216 735 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l216_2 : check priceData P216 735 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft216 : checked priceData P216 735 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l216_0,l216_1,l216_2,Bool.and_self]

private theorem r216_0 : check priceData P216 735 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r216_1 : check priceData P216 735 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r216_2 : check priceData P216 735 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight216 : checked priceData P216 735 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r216_0,r216_1,r216_2,Bool.and_self]

end Spencer.Empirical.A269956
