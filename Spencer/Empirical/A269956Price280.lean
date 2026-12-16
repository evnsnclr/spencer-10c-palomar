module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan280

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price280 : chart.good P280 :=
  Cubic.Price.certify chart q280 (by decide) checkedLeft280 checkedRight280

end Spencer.Empirical.A269956
