module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan177

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price177 : chart.good P177 :=
  Cubic.Price.certify chart q177 (by decide) checkedLeft177 checkedRight177

end Spencer.Empirical.A269956
