module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan048

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price048 : chart.good P048 :=
  Cubic.Price.certify chart q048 (by decide) checkedLeft048 checkedRight048

end Spencer.Empirical.A269956
