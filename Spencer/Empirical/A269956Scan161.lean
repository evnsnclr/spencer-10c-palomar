module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l161_0 : check priceData P161 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l161_1 : check priceData P161 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l161_2 : check priceData P161 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l161_3 : check priceData P161 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l161_4 : check priceData P161 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft161 : checked priceData P161 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l161_0,l161_1,l161_2,l161_3,l161_4,Bool.and_self]

private theorem r161_0 : check priceData P161 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r161_1 : check priceData P161 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r161_2 : check priceData P161 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r161_3 : check priceData P161 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r161_4 : check priceData P161 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight161 : checked priceData P161 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r161_0,r161_1,r161_2,r161_3,r161_4,Bool.and_self]

end Spencer.Empirical.A269956
