module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l160_0 : check priceData P160 575 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l160_1 : check priceData P160 575 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l160_2 : check priceData P160 575 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft160 : checked priceData P160 575 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l160_0,l160_1,l160_2,Bool.and_self]

private theorem r160_0 : check priceData P160 575 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r160_1 : check priceData P160 575 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r160_2 : check priceData P160 575 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight160 : checked priceData P160 575 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r160_0,r160_1,r160_2,Bool.and_self]

end Spencer.Empirical.A269956
