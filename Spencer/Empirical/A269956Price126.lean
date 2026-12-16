module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan126

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price126 : chart.good P126 :=
  Cubic.Price.certify chart q126 (by decide) checkedLeft126 checkedRight126

end Spencer.Empirical.A269956
