module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan071

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price071 : chart.good P071 :=
  Cubic.Price.certify chart q071 (by decide) checkedLeft071 checkedRight071

end Spencer.Empirical.A269956
