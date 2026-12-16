module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan101

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price101 : chart.good P101 :=
  Cubic.Price.certify chart q101 (by decide) checkedLeft101 checkedRight101

end Spencer.Empirical.A269956
