module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan116

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price116 : chart.good P116 :=
  Cubic.Price.certify chart q116 (by decide) checkedLeft116 checkedRight116

end Spencer.Empirical.A269956
