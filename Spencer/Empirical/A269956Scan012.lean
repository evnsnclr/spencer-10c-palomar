module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel001

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l012_0 : check priceData P012 767 23 15 12 .left .left 8 0 = true := by decide +kernel
private theorem l012_1 : check priceData P012 767 23 15 12 .left .left 8 1 = true := by decide +kernel
private theorem l012_2 : check priceData P012 767 23 15 12 .left .left 8 2 = true := by decide +kernel
private theorem l012_3 : check priceData P012 767 23 15 12 .left .left 8 3 = true := by decide +kernel
private theorem l012_4 : check priceData P012 767 23 15 12 .left .left 8 4 = true := by decide +kernel
private theorem l012_5 : check priceData P012 767 23 15 12 .left .left 8 5 = true := by decide +kernel
private theorem l012_6 : check priceData P012 767 23 15 12 .left .left 8 6 = true := by decide +kernel
private theorem l012_7 : check priceData P012 767 23 15 12 .left .left 8 7 = true := by decide +kernel

theorem checkedLeft012 : checked priceData P012 767 23 15 12 .left .left 8 = true := by
  simp only [checked,show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,List.all_cons,List.all_nil,
    l012_0,l012_1,l012_2,l012_3,l012_4,l012_5,l012_6,l012_7,Bool.and_self]

private theorem r012_0 : check priceData P012 767 23 15 12 .right .plain 8 0 = true := by decide +kernel
private theorem r012_1 : check priceData P012 767 23 15 12 .right .plain 8 1 = true := by decide +kernel
private theorem r012_2 : check priceData P012 767 23 15 12 .right .plain 8 2 = true := by decide +kernel
private theorem r012_3 : check priceData P012 767 23 15 12 .right .plain 8 3 = true := by decide +kernel
private theorem r012_4 : check priceData P012 767 23 15 12 .right .plain 8 4 = true := by decide +kernel
private theorem r012_5 : check priceData P012 767 23 15 12 .right .plain 8 5 = true := by decide +kernel
private theorem r012_6 : check priceData P012 767 23 15 12 .right .plain 8 6 = true := by decide +kernel
private theorem r012_7 : check priceData P012 767 23 15 12 .right .plain 8 7 = true := by decide +kernel

theorem checkedRight012 : checked priceData P012 767 23 15 12 .right .plain 8 = true := by
  simp only [checked,show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,List.all_cons,List.all_nil,
    r012_0,r012_1,r012_2,r012_3,r012_4,r012_5,r012_6,r012_7,Bool.and_self]

end Spencer.Empirical.A269956
