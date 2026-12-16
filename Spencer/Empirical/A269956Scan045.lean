module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel005

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l045_0 : check priceData P045 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l045_1 : check priceData P045 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l045_2 : check priceData P045 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft045 : checked priceData P045 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l045_0,l045_1,l045_2,Bool.and_self]

private theorem r045_0 : check priceData P045 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r045_1 : check priceData P045 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r045_2 : check priceData P045 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight045 : checked priceData P045 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r045_0,r045_1,r045_2,Bool.and_self]

end Spencer.Empirical.A269956
