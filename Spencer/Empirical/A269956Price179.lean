module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan179

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price179 : chart.good P179 :=
  Cubic.Price.certify chart q179 (by decide) checkedLeft179 checkedRight179

end Spencer.Empirical.A269956
