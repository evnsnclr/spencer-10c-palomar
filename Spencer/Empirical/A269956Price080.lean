module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan080

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price080 : chart.good P080 :=
  Cubic.Price.certify chart q080 (by decide) checkedLeft080 checkedRight080

end Spencer.Empirical.A269956
