module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l166_0 : check priceData P166 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l166_1 : check priceData P166 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l166_2 : check priceData P166 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l166_3 : check priceData P166 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l166_4 : check priceData P166 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft166 : checked priceData P166 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l166_0,l166_1,l166_2,l166_3,l166_4,Bool.and_self]

private theorem r166_0 : check priceData P166 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r166_1 : check priceData P166 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r166_2 : check priceData P166 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r166_3 : check priceData P166 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r166_4 : check priceData P166 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight166 : checked priceData P166 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r166_0,r166_1,r166_2,r166_3,r166_4,Bool.and_self]

end Spencer.Empirical.A269956
