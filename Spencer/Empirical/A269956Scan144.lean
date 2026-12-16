module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel018

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l144_0 : check priceData P144 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l144_1 : check priceData P144 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l144_2 : check priceData P144 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l144_3 : check priceData P144 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l144_4 : check priceData P144 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft144 : checked priceData P144 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l144_0,l144_1,l144_2,l144_3,l144_4,Bool.and_self]

private theorem r144_0 : check priceData P144 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r144_1 : check priceData P144 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r144_2 : check priceData P144 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r144_3 : check priceData P144 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r144_4 : check priceData P144 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight144 : checked priceData P144 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r144_0,r144_1,r144_2,r144_3,r144_4,Bool.and_self]

end Spencer.Empirical.A269956
