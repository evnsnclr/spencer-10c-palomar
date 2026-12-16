module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan007

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price007 : chart.good P007 :=
  Cubic.Price.certify chart q007 (by decide) checkedLeft007 checkedRight007

end Spencer.Empirical.A269956
