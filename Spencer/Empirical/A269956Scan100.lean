module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel012

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l100_0 : check priceData P100 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l100_1 : check priceData P100 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l100_2 : check priceData P100 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l100_3 : check priceData P100 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l100_4 : check priceData P100 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft100 : checked priceData P100 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l100_0,l100_1,l100_2,l100_3,l100_4,Bool.and_self]

private theorem r100_0 : check priceData P100 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r100_1 : check priceData P100 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r100_2 : check priceData P100 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r100_3 : check priceData P100 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r100_4 : check priceData P100 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight100 : checked priceData P100 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r100_0,r100_1,r100_2,r100_3,r100_4,Bool.and_self]

end Spencer.Empirical.A269956
