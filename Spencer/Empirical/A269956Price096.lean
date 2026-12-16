module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan096

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price096 : chart.good P096 :=
  Cubic.Price.certify chart q096 (by decide) checkedLeft096 checkedRight096

end Spencer.Empirical.A269956
