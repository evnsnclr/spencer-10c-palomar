module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan215

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price215 : chart.good P215 :=
  Cubic.Price.certify chart q215 (by decide) checkedLeft215 checkedRight215

end Spencer.Empirical.A269956
