module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan003

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price003 : chart.good P003 :=
  Cubic.Price.certify chart q003 (by decide) checkedLeft003 checkedRight003

end Spencer.Empirical.A269956
