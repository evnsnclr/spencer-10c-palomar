module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan223

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price223 : chart.good P223 :=
  Cubic.Price.certify chart q223 (by decide) checkedLeft223 checkedRight223

end Spencer.Empirical.A269956
