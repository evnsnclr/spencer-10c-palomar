module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel022

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l177_0 : check priceData P177 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l177_1 : check priceData P177 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l177_2 : check priceData P177 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft177 : checked priceData P177 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l177_0,l177_1,l177_2,Bool.and_self]

private theorem r177_0 : check priceData P177 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r177_1 : check priceData P177 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r177_2 : check priceData P177 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight177 : checked priceData P177 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r177_0,r177_1,r177_2,Bool.and_self]

end Spencer.Empirical.A269956
