module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan094

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price094 : chart.good P094 :=
  Cubic.Price.certify chart q094 (by decide) checkedLeft094 checkedRight094

end Spencer.Empirical.A269956
