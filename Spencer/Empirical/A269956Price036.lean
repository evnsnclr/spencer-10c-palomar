module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan036

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price036 : chart.good P036 :=
  Cubic.Price.certify chart q036 (by decide) checkedLeft036 checkedRight036

end Spencer.Empirical.A269956
