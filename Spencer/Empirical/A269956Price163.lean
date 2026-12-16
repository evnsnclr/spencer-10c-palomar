module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan163

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price163 : chart.good P163 :=
  Cubic.Price.certify chart q163 (by decide) checkedLeft163 checkedRight163

end Spencer.Empirical.A269956
