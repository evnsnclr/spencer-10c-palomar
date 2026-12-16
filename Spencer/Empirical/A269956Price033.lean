module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan033

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price033 : chart.good P033 :=
  Cubic.Price.certify chart q033 (by decide) checkedLeft033 checkedRight033

end Spencer.Empirical.A269956
