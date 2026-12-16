module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan075

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price075 : chart.good P075 :=
  Cubic.Price.certify chart q075 (by decide) checkedLeft075 checkedRight075

end Spencer.Empirical.A269956
