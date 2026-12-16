module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan257

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price257 : chart.good P257 :=
  Cubic.Price.certify chart q257 (by decide) checkedLeft257 checkedRight257

end Spencer.Empirical.A269956
