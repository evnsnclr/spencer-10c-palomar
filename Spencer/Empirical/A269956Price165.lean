module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan165

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price165 : chart.good P165 :=
  Cubic.Price.certify chart q165 (by decide) checkedLeft165 checkedRight165

end Spencer.Empirical.A269956
