module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan142

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price142 : chart.good P142 :=
  Cubic.Price.certify chart q142 (by decide) checkedLeft142 checkedRight142

end Spencer.Empirical.A269956
