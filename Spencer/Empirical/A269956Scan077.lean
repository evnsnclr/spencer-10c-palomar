module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel009

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l077_0 : check priceData P077 671 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l077_1 : check priceData P077 671 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l077_2 : check priceData P077 671 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l077_3 : check priceData P077 671 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l077_4 : check priceData P077 671 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l077_5 : check priceData P077 671 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l077_6 : check priceData P077 671 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft077 : checked priceData P077 671 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l077_0,l077_1,l077_2,l077_3,l077_4,l077_5,l077_6,Bool.and_self]

private theorem r077_0 : check priceData P077 671 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r077_1 : check priceData P077 671 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r077_2 : check priceData P077 671 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r077_3 : check priceData P077 671 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r077_4 : check priceData P077 671 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r077_5 : check priceData P077 671 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r077_6 : check priceData P077 671 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight077 : checked priceData P077 671 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r077_0,r077_1,r077_2,r077_3,r077_4,r077_5,r077_6,Bool.and_self]

end Spencer.Empirical.A269956
