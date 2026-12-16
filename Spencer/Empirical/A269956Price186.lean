module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan186

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price186 : chart.good P186 :=
  Cubic.Price.certify chart q186 (by decide) checkedLeft186 checkedRight186

end Spencer.Empirical.A269956
