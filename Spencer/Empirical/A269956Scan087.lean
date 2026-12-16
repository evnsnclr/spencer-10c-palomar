module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel010

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l087_0 : check priceData P087 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l087_1 : check priceData P087 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l087_2 : check priceData P087 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft087 : checked priceData P087 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l087_0,l087_1,l087_2,Bool.and_self]

private theorem r087_0 : check priceData P087 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r087_1 : check priceData P087 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r087_2 : check priceData P087 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight087 : checked priceData P087 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r087_0,r087_1,r087_2,Bool.and_self]

end Spencer.Empirical.A269956
