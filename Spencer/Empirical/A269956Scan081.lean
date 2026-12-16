module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel010

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l081_0 : check priceData P081 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l081_1 : check priceData P081 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l081_2 : check priceData P081 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l081_3 : check priceData P081 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l081_4 : check priceData P081 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft081 : checked priceData P081 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l081_0,l081_1,l081_2,l081_3,l081_4,Bool.and_self]

private theorem r081_0 : check priceData P081 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r081_1 : check priceData P081 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r081_2 : check priceData P081 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r081_3 : check priceData P081 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r081_4 : check priceData P081 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight081 : checked priceData P081 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r081_0,r081_1,r081_2,r081_3,r081_4,Bool.and_self]

end Spencer.Empirical.A269956
