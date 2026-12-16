module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel025

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l202_0 : check priceData P202 863 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l202_1 : check priceData P202 863 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l202_2 : check priceData P202 863 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l202_3 : check priceData P202 863 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l202_4 : check priceData P202 863 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft202 : checked priceData P202 863 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l202_0,l202_1,l202_2,l202_3,l202_4,Bool.and_self]

private theorem r202_0 : check priceData P202 863 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r202_1 : check priceData P202 863 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r202_2 : check priceData P202 863 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r202_3 : check priceData P202 863 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r202_4 : check priceData P202 863 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight202 : checked priceData P202 863 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r202_0,r202_1,r202_2,r202_3,r202_4,Bool.and_self]

end Spencer.Empirical.A269956
