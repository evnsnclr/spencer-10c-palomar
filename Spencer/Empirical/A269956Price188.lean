module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan188

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price188 : chart.good P188 :=
  Cubic.Price.certify chart q188 (by decide) checkedLeft188 checkedRight188

end Spencer.Empirical.A269956
