module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel015

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l127_0 : check priceData P127 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l127_1 : check priceData P127 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l127_2 : check priceData P127 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l127_3 : check priceData P127 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l127_4 : check priceData P127 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft127 : checked priceData P127 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l127_0,l127_1,l127_2,l127_3,l127_4,Bool.and_self]

private theorem r127_0 : check priceData P127 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r127_1 : check priceData P127 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r127_2 : check priceData P127 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r127_3 : check priceData P127 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r127_4 : check priceData P127 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight127 : checked priceData P127 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r127_0,r127_1,r127_2,r127_3,r127_4,Bool.and_self]

end Spencer.Empirical.A269956
