module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan018

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price018 : chart.good P018 :=
  Cubic.Price.certify chart q018 (by decide) checkedLeft018 checkedRight018

end Spencer.Empirical.A269956
