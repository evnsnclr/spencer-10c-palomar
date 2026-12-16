module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel000

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l005_0 : check priceData P005 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l005_1 : check priceData P005 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l005_2 : check priceData P005 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l005_3 : check priceData P005 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l005_4 : check priceData P005 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft005 : checked priceData P005 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l005_0,l005_1,l005_2,l005_3,l005_4,Bool.and_self]

private theorem r005_0 : check priceData P005 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r005_1 : check priceData P005 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r005_2 : check priceData P005 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r005_3 : check priceData P005 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r005_4 : check priceData P005 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight005 : checked priceData P005 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r005_0,r005_1,r005_2,r005_3,r005_4,Bool.and_self]

end Spencer.Empirical.A269956
