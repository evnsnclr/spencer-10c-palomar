module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel016

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l129_0 : check priceData P129 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l129_1 : check priceData P129 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l129_2 : check priceData P129 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l129_3 : check priceData P129 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l129_4 : check priceData P129 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft129 : checked priceData P129 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l129_0,l129_1,l129_2,l129_3,l129_4,Bool.and_self]

private theorem r129_0 : check priceData P129 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r129_1 : check priceData P129 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r129_2 : check priceData P129 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r129_3 : check priceData P129 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r129_4 : check priceData P129 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight129 : checked priceData P129 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r129_0,r129_1,r129_2,r129_3,r129_4,Bool.and_self]

end Spencer.Empirical.A269956
