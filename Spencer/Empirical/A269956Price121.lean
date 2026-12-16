module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan121

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price121 : chart.good P121 :=
  Cubic.Price.certify chart q121 (by decide) checkedLeft121 checkedRight121

end Spencer.Empirical.A269956
