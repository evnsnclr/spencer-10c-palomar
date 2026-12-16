module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan112

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price112 : chart.good P112 :=
  Cubic.Price.certify chart q112 (by decide) checkedLeft112 checkedRight112

end Spencer.Empirical.A269956
