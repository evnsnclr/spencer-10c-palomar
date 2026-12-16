module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel023

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l188_0 : check priceData P188 767 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l188_1 : check priceData P188 767 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l188_2 : check priceData P188 767 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l188_3 : check priceData P188 767 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l188_4 : check priceData P188 767 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft188 : checked priceData P188 767 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l188_0,l188_1,l188_2,l188_3,l188_4,Bool.and_self]

private theorem r188_0 : check priceData P188 767 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r188_1 : check priceData P188 767 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r188_2 : check priceData P188 767 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r188_3 : check priceData P188 767 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r188_4 : check priceData P188 767 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight188 : checked priceData P188 767 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r188_0,r188_1,r188_2,r188_3,r188_4,Bool.and_self]

end Spencer.Empirical.A269956
