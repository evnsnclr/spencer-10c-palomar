module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan001

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price001 : chart.good P001 :=
  Cubic.Price.certify chart q001 (by decide) checkedLeft001 checkedRight001

end Spencer.Empirical.A269956
