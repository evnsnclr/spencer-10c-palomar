module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan089

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price089 : chart.good P089 :=
  Cubic.Price.certify chart q089 (by decide) checkedLeft089 checkedRight089

end Spencer.Empirical.A269956
