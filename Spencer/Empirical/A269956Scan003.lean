module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel000

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l003_0 : check priceData P003 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l003_1 : check priceData P003 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l003_2 : check priceData P003 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l003_3 : check priceData P003 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l003_4 : check priceData P003 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft003 : checked priceData P003 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l003_0,l003_1,l003_2,l003_3,l003_4,Bool.and_self]

private theorem r003_0 : check priceData P003 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r003_1 : check priceData P003 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r003_2 : check priceData P003 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r003_3 : check priceData P003 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r003_4 : check priceData P003 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight003 : checked priceData P003 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r003_0,r003_1,r003_2,r003_3,r003_4,Bool.and_self]

end Spencer.Empirical.A269956
