module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan187

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price187 : chart.good P187 :=
  Cubic.Price.certify chart q187 (by decide) checkedLeft187 checkedRight187

end Spencer.Empirical.A269956
