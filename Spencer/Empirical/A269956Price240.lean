module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan240

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price240 : chart.good P240 :=
  Cubic.Price.certify chart q240 (by decide) checkedLeft240 checkedRight240

end Spencer.Empirical.A269956
