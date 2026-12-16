module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan004

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price004 : chart.good P004 :=
  Cubic.Price.certify chart q004 (by decide) checkedLeft004 checkedRight004

end Spencer.Empirical.A269956
