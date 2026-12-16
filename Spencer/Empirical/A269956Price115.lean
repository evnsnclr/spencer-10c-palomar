module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan115

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price115 : chart.good P115 :=
  Cubic.Price.certify chart q115 (by decide) checkedLeft115 checkedRight115

end Spencer.Empirical.A269956
