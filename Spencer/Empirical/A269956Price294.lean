module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan294

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price294 : chart.good P294 :=
  Cubic.Price.certify chart q294 (by decide) checkedLeft294 checkedRight294

end Spencer.Empirical.A269956
