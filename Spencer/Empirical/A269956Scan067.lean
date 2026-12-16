module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel008

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l067_0 : check priceData P067 735 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l067_1 : check priceData P067 735 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l067_2 : check priceData P067 735 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l067_3 : check priceData P067 735 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l067_4 : check priceData P067 735 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l067_5 : check priceData P067 735 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l067_6 : check priceData P067 735 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft067 : checked priceData P067 735 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l067_0,l067_1,l067_2,l067_3,l067_4,l067_5,l067_6,Bool.and_self]

private theorem r067_0 : check priceData P067 735 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r067_1 : check priceData P067 735 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r067_2 : check priceData P067 735 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r067_3 : check priceData P067 735 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r067_4 : check priceData P067 735 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r067_5 : check priceData P067 735 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r067_6 : check priceData P067 735 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight067 : checked priceData P067 735 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r067_0,r067_1,r067_2,r067_3,r067_4,r067_5,r067_6,Bool.and_self]

end Spencer.Empirical.A269956
