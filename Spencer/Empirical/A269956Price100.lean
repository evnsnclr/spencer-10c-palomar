module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan100

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price100 : chart.good P100 :=
  Cubic.Price.certify chart q100 (by decide) checkedLeft100 checkedRight100

end Spencer.Empirical.A269956
