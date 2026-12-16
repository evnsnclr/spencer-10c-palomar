module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan091

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price091 : chart.good P091 :=
  Cubic.Price.certify chart q091 (by decide) checkedLeft091 checkedRight091

end Spencer.Empirical.A269956
