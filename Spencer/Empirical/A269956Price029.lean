module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan029

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price029 : chart.good P029 :=
  Cubic.Price.certify chart q029 (by decide) checkedLeft029 checkedRight029

end Spencer.Empirical.A269956
