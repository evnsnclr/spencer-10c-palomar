module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan210

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price210 : chart.good P210 :=
  Cubic.Price.certify chart q210 (by decide) checkedLeft210 checkedRight210

end Spencer.Empirical.A269956
