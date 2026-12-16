module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan226

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price226 : chart.good P226 :=
  Cubic.Price.certify chart q226 (by decide) checkedLeft226 checkedRight226

end Spencer.Empirical.A269956
