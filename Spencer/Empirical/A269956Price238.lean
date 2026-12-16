module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan238

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price238 : chart.good P238 :=
  Cubic.Price.certify chart q238 (by decide) checkedLeft238 checkedRight238

end Spencer.Empirical.A269956
