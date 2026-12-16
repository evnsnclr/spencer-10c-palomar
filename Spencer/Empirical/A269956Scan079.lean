module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel009

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l079_0 : check priceData P079 703 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l079_1 : check priceData P079 703 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l079_2 : check priceData P079 703 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l079_3 : check priceData P079 703 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l079_4 : check priceData P079 703 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l079_5 : check priceData P079 703 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l079_6 : check priceData P079 703 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft079 : checked priceData P079 703 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l079_0,l079_1,l079_2,l079_3,l079_4,l079_5,l079_6,Bool.and_self]

private theorem r079_0 : check priceData P079 703 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r079_1 : check priceData P079 703 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r079_2 : check priceData P079 703 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r079_3 : check priceData P079 703 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r079_4 : check priceData P079 703 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r079_5 : check priceData P079 703 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r079_6 : check priceData P079 703 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight079 : checked priceData P079 703 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r079_0,r079_1,r079_2,r079_3,r079_4,r079_5,r079_6,Bool.and_self]

end Spencer.Empirical.A269956
