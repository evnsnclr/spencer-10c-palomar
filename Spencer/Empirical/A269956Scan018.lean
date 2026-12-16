module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel002

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l018_0 : check priceData P018 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l018_1 : check priceData P018 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l018_2 : check priceData P018 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l018_3 : check priceData P018 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l018_4 : check priceData P018 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft018 : checked priceData P018 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l018_0,l018_1,l018_2,l018_3,l018_4,Bool.and_self]

private theorem r018_0 : check priceData P018 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r018_1 : check priceData P018 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r018_2 : check priceData P018 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r018_3 : check priceData P018 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r018_4 : check priceData P018 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight018 : checked priceData P018 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r018_0,r018_1,r018_2,r018_3,r018_4,Bool.and_self]

end Spencer.Empirical.A269956
