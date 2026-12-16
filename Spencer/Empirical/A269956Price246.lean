module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan246

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price246 : chart.good P246 :=
  Cubic.Price.certify chart q246 (by decide) checkedLeft246 checkedRight246

end Spencer.Empirical.A269956
