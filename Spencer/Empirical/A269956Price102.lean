module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan102

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price102 : chart.good P102 :=
  Cubic.Price.certify chart q102 (by decide) checkedLeft102 checkedRight102

end Spencer.Empirical.A269956
