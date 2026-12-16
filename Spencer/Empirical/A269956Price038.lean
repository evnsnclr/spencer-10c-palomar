module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan038

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price038 : chart.good P038 :=
  Cubic.Price.certify chart q038 (by decide) checkedLeft038 checkedRight038

end Spencer.Empirical.A269956
