module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel027

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l220_0 : check priceData P220 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l220_1 : check priceData P220 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l220_2 : check priceData P220 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l220_3 : check priceData P220 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l220_4 : check priceData P220 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft220 : checked priceData P220 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l220_0,l220_1,l220_2,l220_3,l220_4,Bool.and_self]

private theorem r220_0 : check priceData P220 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r220_1 : check priceData P220 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r220_2 : check priceData P220 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r220_3 : check priceData P220 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r220_4 : check priceData P220 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight220 : checked priceData P220 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r220_0,r220_1,r220_2,r220_3,r220_4,Bool.and_self]

end Spencer.Empirical.A269956
