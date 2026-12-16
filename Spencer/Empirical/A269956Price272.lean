module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan272

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price272 : chart.good P272 :=
  Cubic.Price.certify chart q272 (by decide) checkedLeft272 checkedRight272

end Spencer.Empirical.A269956
