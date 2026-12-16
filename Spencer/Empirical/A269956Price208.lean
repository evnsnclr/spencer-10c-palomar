module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan208

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price208 : chart.good P208 :=
  Cubic.Price.certify chart q208 (by decide) checkedLeft208 checkedRight208

end Spencer.Empirical.A269956
