module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan288

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price288 : chart.good P288 :=
  Cubic.Price.certify chart q288 (by decide) checkedLeft288 checkedRight288

end Spencer.Empirical.A269956
