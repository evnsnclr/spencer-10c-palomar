module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan267

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price267 : chart.good P267 :=
  Cubic.Price.certify chart q267 (by decide) checkedLeft267 checkedRight267

end Spencer.Empirical.A269956
