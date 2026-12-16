module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan284

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price284 : chart.good P284 :=
  Cubic.Price.certify chart q284 (by decide) checkedLeft284 checkedRight284

end Spencer.Empirical.A269956
