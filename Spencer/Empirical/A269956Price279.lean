module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan279

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price279 : chart.good P279 :=
  Cubic.Price.certify chart q279 (by decide) checkedLeft279 checkedRight279

end Spencer.Empirical.A269956
