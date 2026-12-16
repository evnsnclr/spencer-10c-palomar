module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel028

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l226_0 : check priceData P226 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l226_1 : check priceData P226 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l226_2 : check priceData P226 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft226 : checked priceData P226 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l226_0,l226_1,l226_2,Bool.and_self]

private theorem r226_0 : check priceData P226 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r226_1 : check priceData P226 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r226_2 : check priceData P226 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight226 : checked priceData P226 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r226_0,r226_1,r226_2,Bool.and_self]

end Spencer.Empirical.A269956
