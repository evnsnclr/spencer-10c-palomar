module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel008

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l069_0 : check priceData P069 767 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l069_1 : check priceData P069 767 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l069_2 : check priceData P069 767 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l069_3 : check priceData P069 767 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l069_4 : check priceData P069 767 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft069 : checked priceData P069 767 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l069_0,l069_1,l069_2,l069_3,l069_4,Bool.and_self]

private theorem r069_0 : check priceData P069 767 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r069_1 : check priceData P069 767 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r069_2 : check priceData P069 767 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r069_3 : check priceData P069 767 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r069_4 : check priceData P069 767 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight069 : checked priceData P069 767 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r069_0,r069_1,r069_2,r069_3,r069_4,Bool.and_self]

end Spencer.Empirical.A269956
