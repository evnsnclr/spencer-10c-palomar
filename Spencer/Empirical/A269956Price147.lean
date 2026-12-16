module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan147

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price147 : chart.good P147 :=
  Cubic.Price.certify chart q147 (by decide) checkedLeft147 checkedRight147

end Spencer.Empirical.A269956
