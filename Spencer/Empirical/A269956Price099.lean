module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan099

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price099 : chart.good P099 :=
  Cubic.Price.certify chart q099 (by decide) checkedLeft099 checkedRight099

end Spencer.Empirical.A269956
