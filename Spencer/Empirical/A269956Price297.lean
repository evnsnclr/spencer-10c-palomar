module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan297

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price297 : chart.good P297 :=
  Cubic.Price.certify chart q297 (by decide) checkedLeft297 checkedRight297

end Spencer.Empirical.A269956
