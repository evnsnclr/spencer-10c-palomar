module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan062

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price062 : chart.good P062 :=
  Cubic.Price.certify chart q062 (by decide) checkedLeft062 checkedRight062

end Spencer.Empirical.A269956
