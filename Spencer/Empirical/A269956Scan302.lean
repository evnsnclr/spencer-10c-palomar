module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel037

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l302_0 : check priceData P302 767 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l302_1 : check priceData P302 767 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l302_2 : check priceData P302 767 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l302_3 : check priceData P302 767 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft302 : checked priceData P302 767 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l302_0,l302_1,l302_2,l302_3,Bool.and_self]

private theorem r302_0 : check priceData P302 767 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r302_1 : check priceData P302 767 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r302_2 : check priceData P302 767 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r302_3 : check priceData P302 767 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight302 : checked priceData P302 767 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r302_0,r302_1,r302_2,r302_3,Bool.and_self]

end Spencer.Empirical.A269956
