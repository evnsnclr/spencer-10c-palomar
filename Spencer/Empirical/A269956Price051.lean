module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan051

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price051 : chart.good P051 :=
  Cubic.Price.certify chart q051 (by decide) checkedLeft051 checkedRight051

end Spencer.Empirical.A269956
