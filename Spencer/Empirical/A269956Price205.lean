module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan205

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price205 : chart.good P205 :=
  Cubic.Price.certify chart q205 (by decide) checkedLeft205 checkedRight205

end Spencer.Empirical.A269956
