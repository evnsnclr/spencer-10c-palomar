module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel015

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l121_0 : check priceData P121 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l121_1 : check priceData P121 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l121_2 : check priceData P121 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft121 : checked priceData P121 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l121_0,l121_1,l121_2,Bool.and_self]

private theorem r121_0 : check priceData P121 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r121_1 : check priceData P121 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r121_2 : check priceData P121 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight121 : checked priceData P121 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r121_0,r121_1,r121_2,Bool.and_self]

end Spencer.Empirical.A269956
