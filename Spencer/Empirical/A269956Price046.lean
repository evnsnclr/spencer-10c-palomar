module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan046

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price046 : chart.good P046 :=
  Cubic.Price.certify chart q046 (by decide) checkedLeft046 checkedRight046

end Spencer.Empirical.A269956
