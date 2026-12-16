module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan160

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price160 : chart.good P160 :=
  Cubic.Price.certify chart q160 (by decide) checkedLeft160 checkedRight160

end Spencer.Empirical.A269956
