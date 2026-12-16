module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan108

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price108 : chart.good P108 :=
  Cubic.Price.certify chart q108 (by decide) checkedLeft108 checkedRight108

end Spencer.Empirical.A269956
