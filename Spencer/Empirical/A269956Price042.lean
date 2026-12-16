module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan042

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price042 : chart.good P042 :=
  Cubic.Price.certify chart q042 (by decide) checkedLeft042 checkedRight042

end Spencer.Empirical.A269956
