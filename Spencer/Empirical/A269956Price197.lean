module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan197

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price197 : chart.good P197 :=
  Cubic.Price.certify chart q197 (by decide) checkedLeft197 checkedRight197

end Spencer.Empirical.A269956
