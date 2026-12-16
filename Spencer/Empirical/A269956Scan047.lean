module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel005

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l047_0 : check priceData P047 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l047_1 : check priceData P047 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l047_2 : check priceData P047 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft047 : checked priceData P047 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l047_0,l047_1,l047_2,Bool.and_self]

private theorem r047_0 : check priceData P047 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r047_1 : check priceData P047 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r047_2 : check priceData P047 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight047 : checked priceData P047 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r047_0,r047_1,r047_2,Bool.and_self]

end Spencer.Empirical.A269956
