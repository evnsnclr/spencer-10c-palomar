module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan192

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price192 : chart.good P192 :=
  Cubic.Price.certify chart q192 (by decide) checkedLeft192 checkedRight192

end Spencer.Empirical.A269956
