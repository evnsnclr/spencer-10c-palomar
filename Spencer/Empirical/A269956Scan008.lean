module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel001

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l008_0 : check priceData P008 767 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l008_1 : check priceData P008 767 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l008_2 : check priceData P008 767 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l008_3 : check priceData P008 767 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l008_4 : check priceData P008 767 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft008 : checked priceData P008 767 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l008_0,l008_1,l008_2,l008_3,l008_4,Bool.and_self]

private theorem r008_0 : check priceData P008 767 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r008_1 : check priceData P008 767 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r008_2 : check priceData P008 767 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r008_3 : check priceData P008 767 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r008_4 : check priceData P008 767 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight008 : checked priceData P008 767 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r008_0,r008_1,r008_2,r008_3,r008_4,Bool.and_self]

end Spencer.Empirical.A269956
