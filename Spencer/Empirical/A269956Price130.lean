module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan130

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price130 : chart.good P130 :=
  Cubic.Price.certify chart q130 (by decide) checkedLeft130 checkedRight130

end Spencer.Empirical.A269956
