module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel023

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l186_0 : check priceData P186 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l186_1 : check priceData P186 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l186_2 : check priceData P186 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l186_3 : check priceData P186 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l186_4 : check priceData P186 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft186 : checked priceData P186 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l186_0,l186_1,l186_2,l186_3,l186_4,Bool.and_self]

private theorem r186_0 : check priceData P186 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r186_1 : check priceData P186 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r186_2 : check priceData P186 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r186_3 : check priceData P186 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r186_4 : check priceData P186 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight186 : checked priceData P186 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r186_0,r186_1,r186_2,r186_3,r186_4,Bool.and_self]

end Spencer.Empirical.A269956
