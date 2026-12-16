module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel035

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l282_0 : check priceData P282 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l282_1 : check priceData P282 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l282_2 : check priceData P282 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l282_3 : check priceData P282 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft282 : checked priceData P282 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l282_0,l282_1,l282_2,l282_3,Bool.and_self]

private theorem r282_0 : check priceData P282 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r282_1 : check priceData P282 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r282_2 : check priceData P282 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r282_3 : check priceData P282 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight282 : checked priceData P282 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r282_0,r282_1,r282_2,r282_3,Bool.and_self]

end Spencer.Empirical.A269956
