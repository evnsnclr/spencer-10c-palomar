module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel010

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l082_0 : check priceData P082 639 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l082_1 : check priceData P082 639 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l082_2 : check priceData P082 639 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l082_3 : check priceData P082 639 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l082_4 : check priceData P082 639 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft082 : checked priceData P082 639 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l082_0,l082_1,l082_2,l082_3,l082_4,Bool.and_self]

private theorem r082_0 : check priceData P082 639 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r082_1 : check priceData P082 639 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r082_2 : check priceData P082 639 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r082_3 : check priceData P082 639 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r082_4 : check priceData P082 639 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight082 : checked priceData P082 639 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r082_0,r082_1,r082_2,r082_3,r082_4,Bool.and_self]

end Spencer.Empirical.A269956
