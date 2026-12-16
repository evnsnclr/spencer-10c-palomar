module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan253

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price253 : chart.good P253 :=
  Cubic.Price.certify chart q253 (by decide) checkedLeft253 checkedRight253

end Spencer.Empirical.A269956
