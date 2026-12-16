module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan247

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price247 : chart.good P247 :=
  Cubic.Price.certify chart q247 (by decide) checkedLeft247 checkedRight247

end Spencer.Empirical.A269956
