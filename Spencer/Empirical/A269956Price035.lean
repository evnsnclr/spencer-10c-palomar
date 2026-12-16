module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan035

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price035 : chart.good P035 :=
  Cubic.Price.certify chart q035 (by decide) checkedLeft035 checkedRight035

end Spencer.Empirical.A269956
