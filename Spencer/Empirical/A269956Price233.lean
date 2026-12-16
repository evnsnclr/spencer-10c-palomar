module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan233

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price233 : chart.good P233 :=
  Cubic.Price.certify chart q233 (by decide) checkedLeft233 checkedRight233

end Spencer.Empirical.A269956
