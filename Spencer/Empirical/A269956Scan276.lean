module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel034

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l276_0 : check priceData P276 671 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l276_1 : check priceData P276 671 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l276_2 : check priceData P276 671 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l276_3 : check priceData P276 671 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft276 : checked priceData P276 671 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l276_0,l276_1,l276_2,l276_3,Bool.and_self]

private theorem r276_0 : check priceData P276 671 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r276_1 : check priceData P276 671 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r276_2 : check priceData P276 671 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r276_3 : check priceData P276 671 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight276 : checked priceData P276 671 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r276_0,r276_1,r276_2,r276_3,Bool.and_self]

end Spencer.Empirical.A269956
