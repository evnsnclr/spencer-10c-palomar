module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel004

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l036_0 : check priceData P036 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l036_1 : check priceData P036 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l036_2 : check priceData P036 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l036_3 : check priceData P036 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l036_4 : check priceData P036 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft036 : checked priceData P036 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l036_0,l036_1,l036_2,l036_3,l036_4,Bool.and_self]

private theorem r036_0 : check priceData P036 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r036_1 : check priceData P036 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r036_2 : check priceData P036 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r036_3 : check priceData P036 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r036_4 : check priceData P036 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight036 : checked priceData P036 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r036_0,r036_1,r036_2,r036_3,r036_4,Bool.and_self]

end Spencer.Empirical.A269956
