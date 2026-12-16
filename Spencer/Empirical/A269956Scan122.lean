module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel015

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l122_0 : check priceData P122 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l122_1 : check priceData P122 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l122_2 : check priceData P122 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft122 : checked priceData P122 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l122_0,l122_1,l122_2,Bool.and_self]

private theorem r122_0 : check priceData P122 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r122_1 : check priceData P122 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r122_2 : check priceData P122 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight122 : checked priceData P122 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r122_0,r122_1,r122_2,Bool.and_self]

end Spencer.Empirical.A269956
