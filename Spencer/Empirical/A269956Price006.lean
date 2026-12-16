module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan006

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price006 : chart.good P006 :=
  Cubic.Price.certify chart q006 (by decide) checkedLeft006 checkedRight006

end Spencer.Empirical.A269956
