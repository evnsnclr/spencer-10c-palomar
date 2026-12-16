module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan090

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price090 : chart.good P090 :=
  Cubic.Price.certify chart q090 (by decide) checkedLeft090 checkedRight090

end Spencer.Empirical.A269956
