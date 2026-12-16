module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan132

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price132 : chart.good P132 :=
  Cubic.Price.certify chart q132 (by decide) checkedLeft132 checkedRight132

end Spencer.Empirical.A269956
