module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan019

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price019 : chart.good P019 :=
  Cubic.Price.certify chart q019 (by decide) checkedLeft019 checkedRight019

end Spencer.Empirical.A269956
