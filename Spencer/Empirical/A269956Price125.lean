module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan125

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price125 : chart.good P125 :=
  Cubic.Price.certify chart q125 (by decide) checkedLeft125 checkedRight125

end Spencer.Empirical.A269956
