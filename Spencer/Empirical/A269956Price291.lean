module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan291

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price291 : chart.good P291 :=
  Cubic.Price.certify chart q291 (by decide) checkedLeft291 checkedRight291

end Spencer.Empirical.A269956
