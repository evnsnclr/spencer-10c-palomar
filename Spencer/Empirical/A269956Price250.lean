module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan250

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price250 : chart.good P250 :=
  Cubic.Price.certify chart q250 (by decide) checkedLeft250 checkedRight250

end Spencer.Empirical.A269956
