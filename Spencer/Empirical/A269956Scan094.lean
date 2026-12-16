module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel011

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l094_0 : check priceData P094 703 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l094_1 : check priceData P094 703 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l094_2 : check priceData P094 703 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l094_3 : check priceData P094 703 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l094_4 : check priceData P094 703 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l094_5 : check priceData P094 703 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l094_6 : check priceData P094 703 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft094 : checked priceData P094 703 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l094_0,l094_1,l094_2,l094_3,l094_4,l094_5,l094_6,Bool.and_self]

private theorem r094_0 : check priceData P094 703 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r094_1 : check priceData P094 703 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r094_2 : check priceData P094 703 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r094_3 : check priceData P094 703 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r094_4 : check priceData P094 703 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r094_5 : check priceData P094 703 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r094_6 : check priceData P094 703 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight094 : checked priceData P094 703 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r094_0,r094_1,r094_2,r094_3,r094_4,r094_5,r094_6,Bool.and_self]

end Spencer.Empirical.A269956
