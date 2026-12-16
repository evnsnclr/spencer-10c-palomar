module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan256

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price256 : chart.good P256 :=
  Cubic.Price.certify chart q256 (by decide) checkedLeft256 checkedRight256

end Spencer.Empirical.A269956
