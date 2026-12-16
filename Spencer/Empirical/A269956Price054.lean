module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan054

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price054 : chart.good P054 :=
  Cubic.Price.certify chart q054 (by decide) checkedLeft054 checkedRight054

end Spencer.Empirical.A269956
