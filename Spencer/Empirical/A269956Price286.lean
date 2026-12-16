module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan286

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price286 : chart.good P286 :=
  Cubic.Price.certify chart q286 (by decide) checkedLeft286 checkedRight286

end Spencer.Empirical.A269956
