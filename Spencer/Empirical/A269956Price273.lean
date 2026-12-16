module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan273

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price273 : chart.good P273 :=
  Cubic.Price.certify chart q273 (by decide) checkedLeft273 checkedRight273

end Spencer.Empirical.A269956
