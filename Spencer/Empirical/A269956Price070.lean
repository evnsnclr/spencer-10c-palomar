module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan070

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price070 : chart.good P070 :=
  Cubic.Price.certify chart q070 (by decide) checkedLeft070 checkedRight070

end Spencer.Empirical.A269956
