module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel037

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l299_0 : check priceData P299 703 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l299_1 : check priceData P299 703 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l299_2 : check priceData P299 703 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l299_3 : check priceData P299 703 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft299 : checked priceData P299 703 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l299_0,l299_1,l299_2,l299_3,Bool.and_self]

private theorem r299_0 : check priceData P299 703 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r299_1 : check priceData P299 703 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r299_2 : check priceData P299 703 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r299_3 : check priceData P299 703 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight299 : checked priceData P299 703 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r299_0,r299_1,r299_2,r299_3,Bool.and_self]

end Spencer.Empirical.A269956
