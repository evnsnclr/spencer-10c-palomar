module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel026

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l210_0 : check priceData P210 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l210_1 : check priceData P210 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l210_2 : check priceData P210 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft210 : checked priceData P210 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l210_0,l210_1,l210_2,Bool.and_self]

private theorem r210_0 : check priceData P210 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r210_1 : check priceData P210 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r210_2 : check priceData P210 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight210 : checked priceData P210 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r210_0,r210_1,r210_2,Bool.and_self]

end Spencer.Empirical.A269956
