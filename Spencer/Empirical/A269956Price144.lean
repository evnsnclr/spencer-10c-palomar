module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan144

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price144 : chart.good P144 :=
  Cubic.Price.certify chart q144 (by decide) checkedLeft144 checkedRight144

end Spencer.Empirical.A269956
