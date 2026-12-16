module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel018

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l149_0 : check priceData P149 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l149_1 : check priceData P149 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l149_2 : check priceData P149 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l149_3 : check priceData P149 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l149_4 : check priceData P149 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft149 : checked priceData P149 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l149_0,l149_1,l149_2,l149_3,l149_4,Bool.and_self]

private theorem r149_0 : check priceData P149 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r149_1 : check priceData P149 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r149_2 : check priceData P149 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r149_3 : check priceData P149 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r149_4 : check priceData P149 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight149 : checked priceData P149 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r149_0,r149_1,r149_2,r149_3,r149_4,Bool.and_self]

end Spencer.Empirical.A269956
