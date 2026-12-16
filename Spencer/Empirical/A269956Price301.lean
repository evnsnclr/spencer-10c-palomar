module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan301

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price301 : chart.good P301 :=
  Cubic.Price.certify chart q301 (by decide) checkedLeft301 checkedRight301

end Spencer.Empirical.A269956
