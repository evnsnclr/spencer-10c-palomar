module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan255

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price255 : chart.good P255 :=
  Cubic.Price.certify chart q255 (by decide) checkedLeft255 checkedRight255

end Spencer.Empirical.A269956
