module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan268

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price268 : chart.good P268 :=
  Cubic.Price.certify chart q268 (by decide) checkedLeft268 checkedRight268

end Spencer.Empirical.A269956
