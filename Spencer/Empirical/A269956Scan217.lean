module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel027

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l217_0 : check priceData P217 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l217_1 : check priceData P217 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l217_2 : check priceData P217 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft217 : checked priceData P217 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l217_0,l217_1,l217_2,Bool.and_self]

private theorem r217_0 : check priceData P217 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r217_1 : check priceData P217 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r217_2 : check priceData P217 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight217 : checked priceData P217 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r217_0,r217_1,r217_2,Bool.and_self]

end Spencer.Empirical.A269956
