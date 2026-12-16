module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan138

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price138 : chart.good P138 :=
  Cubic.Price.certify chart q138 (by decide) checkedLeft138 checkedRight138

end Spencer.Empirical.A269956
