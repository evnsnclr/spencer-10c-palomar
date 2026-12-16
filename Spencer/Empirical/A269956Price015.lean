module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan015

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price015 : chart.good P015 :=
  Cubic.Price.certify chart q015 (by decide) checkedLeft015 checkedRight015

end Spencer.Empirical.A269956
