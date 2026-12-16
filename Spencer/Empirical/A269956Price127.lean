module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan127

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price127 : chart.good P127 :=
  Cubic.Price.certify chart q127 (by decide) checkedLeft127 checkedRight127

end Spencer.Empirical.A269956
