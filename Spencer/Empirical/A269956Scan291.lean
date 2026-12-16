module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel036

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l291_0 : check priceData P291 703 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l291_1 : check priceData P291 703 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l291_2 : check priceData P291 703 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l291_3 : check priceData P291 703 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft291 : checked priceData P291 703 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l291_0,l291_1,l291_2,l291_3,Bool.and_self]

private theorem r291_0 : check priceData P291 703 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r291_1 : check priceData P291 703 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r291_2 : check priceData P291 703 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r291_3 : check priceData P291 703 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight291 : checked priceData P291 703 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r291_0,r291_1,r291_2,r291_3,Bool.and_self]

end Spencer.Empirical.A269956
