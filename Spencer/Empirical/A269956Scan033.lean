module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel004

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l033_0 : check priceData P033 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l033_1 : check priceData P033 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l033_2 : check priceData P033 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l033_3 : check priceData P033 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l033_4 : check priceData P033 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft033 : checked priceData P033 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l033_0,l033_1,l033_2,l033_3,l033_4,Bool.and_self]

private theorem r033_0 : check priceData P033 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r033_1 : check priceData P033 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r033_2 : check priceData P033 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r033_3 : check priceData P033 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r033_4 : check priceData P033 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight033 : checked priceData P033 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r033_0,r033_1,r033_2,r033_3,r033_4,Bool.and_self]

end Spencer.Empirical.A269956
