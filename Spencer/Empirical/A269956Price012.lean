module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan012

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price012 : chart.good P012 :=
  Cubic.Price.certify chart q012 (by decide) checkedLeft012 checkedRight012

end Spencer.Empirical.A269956
