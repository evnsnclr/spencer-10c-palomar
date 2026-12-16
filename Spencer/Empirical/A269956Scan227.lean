module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel028

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l227_0 : check priceData P227 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l227_1 : check priceData P227 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l227_2 : check priceData P227 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft227 : checked priceData P227 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l227_0,l227_1,l227_2,Bool.and_self]

private theorem r227_0 : check priceData P227 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r227_1 : check priceData P227 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r227_2 : check priceData P227 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight227 : checked priceData P227 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r227_0,r227_1,r227_2,Bool.and_self]

end Spencer.Empirical.A269956
