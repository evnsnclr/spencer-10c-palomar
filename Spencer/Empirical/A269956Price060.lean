module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan060

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price060 : chart.good P060 :=
  Cubic.Price.certify chart q060 (by decide) checkedLeft060 checkedRight060

end Spencer.Empirical.A269956
