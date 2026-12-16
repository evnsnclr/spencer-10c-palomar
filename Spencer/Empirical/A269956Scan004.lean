module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel000

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l004_0 : check priceData P004 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l004_1 : check priceData P004 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l004_2 : check priceData P004 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l004_3 : check priceData P004 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l004_4 : check priceData P004 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft004 : checked priceData P004 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l004_0,l004_1,l004_2,l004_3,l004_4,Bool.and_self]

private theorem r004_0 : check priceData P004 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r004_1 : check priceData P004 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r004_2 : check priceData P004 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r004_3 : check priceData P004 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r004_4 : check priceData P004 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight004 : checked priceData P004 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r004_0,r004_1,r004_2,r004_3,r004_4,Bool.and_self]

end Spencer.Empirical.A269956
