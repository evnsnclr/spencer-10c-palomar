module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel034

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l275_0 : check priceData P275 671 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l275_1 : check priceData P275 671 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l275_2 : check priceData P275 671 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l275_3 : check priceData P275 671 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft275 : checked priceData P275 671 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l275_0,l275_1,l275_2,l275_3,Bool.and_self]

private theorem r275_0 : check priceData P275 671 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r275_1 : check priceData P275 671 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r275_2 : check priceData P275 671 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r275_3 : check priceData P275 671 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight275 : checked priceData P275 671 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r275_0,r275_1,r275_2,r275_3,Bool.and_self]

end Spencer.Empirical.A269956
