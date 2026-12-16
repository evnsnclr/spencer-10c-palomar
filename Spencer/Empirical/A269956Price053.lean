module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan053

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price053 : chart.good P053 :=
  Cubic.Price.certify chart q053 (by decide) checkedLeft053 checkedRight053

end Spencer.Empirical.A269956
