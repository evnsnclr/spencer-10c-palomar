module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan143

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price143 : chart.good P143 :=
  Cubic.Price.certify chart q143 (by decide) checkedLeft143 checkedRight143

end Spencer.Empirical.A269956
