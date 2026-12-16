module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan244

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price244 : chart.good P244 :=
  Cubic.Price.certify chart q244 (by decide) checkedLeft244 checkedRight244

end Spencer.Empirical.A269956
