module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan030

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price030 : chart.good P030 :=
  Cubic.Price.certify chart q030 (by decide) checkedLeft030 checkedRight030

end Spencer.Empirical.A269956
