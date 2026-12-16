module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan217

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price217 : chart.good P217 :=
  Cubic.Price.certify chart q217 (by decide) checkedLeft217 checkedRight217

end Spencer.Empirical.A269956
