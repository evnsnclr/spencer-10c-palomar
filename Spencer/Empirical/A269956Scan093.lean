module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel011

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l093_0 : check priceData P093 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l093_1 : check priceData P093 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l093_2 : check priceData P093 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l093_3 : check priceData P093 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l093_4 : check priceData P093 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft093 : checked priceData P093 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l093_0,l093_1,l093_2,l093_3,l093_4,Bool.and_self]

private theorem r093_0 : check priceData P093 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r093_1 : check priceData P093 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r093_2 : check priceData P093 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r093_3 : check priceData P093 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r093_4 : check priceData P093 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight093 : checked priceData P093 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r093_0,r093_1,r093_2,r093_3,r093_4,Bool.and_self]

end Spencer.Empirical.A269956
