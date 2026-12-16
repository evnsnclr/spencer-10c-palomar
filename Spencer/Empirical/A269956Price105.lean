module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan105

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price105 : chart.good P105 :=
  Cubic.Price.certify chart q105 (by decide) checkedLeft105 checkedRight105

end Spencer.Empirical.A269956
