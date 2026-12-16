module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan145

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price145 : chart.good P145 :=
  Cubic.Price.certify chart q145 (by decide) checkedLeft145 checkedRight145

end Spencer.Empirical.A269956
