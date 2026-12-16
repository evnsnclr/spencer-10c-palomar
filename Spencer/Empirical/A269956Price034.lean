module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan034

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price034 : chart.good P034 :=
  Cubic.Price.certify chart q034 (by decide) checkedLeft034 checkedRight034

end Spencer.Empirical.A269956
