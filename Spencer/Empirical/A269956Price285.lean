module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan285

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price285 : chart.good P285 :=
  Cubic.Price.certify chart q285 (by decide) checkedLeft285 checkedRight285

end Spencer.Empirical.A269956
