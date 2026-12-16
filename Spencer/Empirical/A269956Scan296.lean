module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel037

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l296_0 : check priceData P296 703 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l296_1 : check priceData P296 703 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l296_2 : check priceData P296 703 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l296_3 : check priceData P296 703 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft296 : checked priceData P296 703 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l296_0,l296_1,l296_2,l296_3,Bool.and_self]

private theorem r296_0 : check priceData P296 703 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r296_1 : check priceData P296 703 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r296_2 : check priceData P296 703 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r296_3 : check priceData P296 703 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight296 : checked priceData P296 703 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r296_0,r296_1,r296_2,r296_3,Bool.and_self]

end Spencer.Empirical.A269956
