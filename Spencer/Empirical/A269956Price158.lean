module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan158

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price158 : chart.good P158 :=
  Cubic.Price.certify chart q158 (by decide) checkedLeft158 checkedRight158

end Spencer.Empirical.A269956
