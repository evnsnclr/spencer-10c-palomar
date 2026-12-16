module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan248

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price248 : chart.good P248 :=
  Cubic.Price.certify chart q248 (by decide) checkedLeft248 checkedRight248

end Spencer.Empirical.A269956
