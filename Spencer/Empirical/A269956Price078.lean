module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan078

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price078 : chart.good P078 :=
  Cubic.Price.certify chart q078 (by decide) checkedLeft078 checkedRight078

end Spencer.Empirical.A269956
