module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan157

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price157 : chart.good P157 :=
  Cubic.Price.certify chart q157 (by decide) checkedLeft157 checkedRight157

end Spencer.Empirical.A269956
