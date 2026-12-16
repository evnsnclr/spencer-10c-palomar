module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan022

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price022 : chart.good P022 :=
  Cubic.Price.certify chart q022 (by decide) checkedLeft022 checkedRight022

end Spencer.Empirical.A269956
