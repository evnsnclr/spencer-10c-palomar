module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel036

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l289_0 : check priceData P289 767 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l289_1 : check priceData P289 767 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l289_2 : check priceData P289 767 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l289_3 : check priceData P289 767 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft289 : checked priceData P289 767 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l289_0,l289_1,l289_2,l289_3,Bool.and_self]

private theorem r289_0 : check priceData P289 767 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r289_1 : check priceData P289 767 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r289_2 : check priceData P289 767 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r289_3 : check priceData P289 767 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight289 : checked priceData P289 767 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r289_0,r289_1,r289_2,r289_3,Bool.and_self]

end Spencer.Empirical.A269956
