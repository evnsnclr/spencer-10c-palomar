module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan077

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price077 : chart.good P077 :=
  Cubic.Price.certify chart q077 (by decide) checkedLeft077 checkedRight077

end Spencer.Empirical.A269956
