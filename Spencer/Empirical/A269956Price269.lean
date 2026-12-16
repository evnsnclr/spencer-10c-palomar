module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan269

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price269 : chart.good P269 :=
  Cubic.Price.certify chart q269 (by decide) checkedLeft269 checkedRight269

end Spencer.Empirical.A269956
