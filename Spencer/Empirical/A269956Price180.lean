module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan180

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price180 : chart.good P180 :=
  Cubic.Price.certify chart q180 (by decide) checkedLeft180 checkedRight180

end Spencer.Empirical.A269956
