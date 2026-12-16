module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan209

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price209 : chart.good P209 :=
  Cubic.Price.certify chart q209 (by decide) checkedLeft209 checkedRight209

end Spencer.Empirical.A269956
