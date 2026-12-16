module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel016

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l131_0 : check priceData P131 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l131_1 : check priceData P131 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l131_2 : check priceData P131 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft131 : checked priceData P131 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l131_0,l131_1,l131_2,Bool.and_self]

private theorem r131_0 : check priceData P131 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r131_1 : check priceData P131 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r131_2 : check priceData P131 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight131 : checked priceData P131 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r131_0,r131_1,r131_2,Bool.and_self]

end Spencer.Empirical.A269956
