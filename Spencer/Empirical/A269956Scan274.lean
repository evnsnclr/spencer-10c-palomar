module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel034

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l274_0 : check priceData P274 703 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l274_1 : check priceData P274 703 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l274_2 : check priceData P274 703 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l274_3 : check priceData P274 703 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft274 : checked priceData P274 703 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l274_0,l274_1,l274_2,l274_3,Bool.and_self]

private theorem r274_0 : check priceData P274 703 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r274_1 : check priceData P274 703 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r274_2 : check priceData P274 703 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r274_3 : check priceData P274 703 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight274 : checked priceData P274 703 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r274_0,r274_1,r274_2,r274_3,Bool.and_self]

end Spencer.Empirical.A269956
