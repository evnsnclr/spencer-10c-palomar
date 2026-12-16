module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan275

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price275 : chart.good P275 :=
  Cubic.Price.certify chart q275 (by decide) checkedLeft275 checkedRight275

end Spencer.Empirical.A269956
