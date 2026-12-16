module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan166

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price166 : chart.good P166 :=
  Cubic.Price.certify chart q166 (by decide) checkedLeft166 checkedRight166

end Spencer.Empirical.A269956
