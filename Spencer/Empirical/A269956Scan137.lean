module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel017

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l137_0 : check priceData P137 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l137_1 : check priceData P137 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l137_2 : check priceData P137 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft137 : checked priceData P137 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l137_0,l137_1,l137_2,Bool.and_self]

private theorem r137_0 : check priceData P137 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r137_1 : check priceData P137 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r137_2 : check priceData P137 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight137 : checked priceData P137 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r137_0,r137_1,r137_2,Bool.and_self]

end Spencer.Empirical.A269956
