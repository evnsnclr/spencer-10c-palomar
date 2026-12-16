module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan304

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price304 : chart.good P304 :=
  Cubic.Price.certify chart q304 (by decide) checkedLeft304 checkedRight304

end Spencer.Empirical.A269956
