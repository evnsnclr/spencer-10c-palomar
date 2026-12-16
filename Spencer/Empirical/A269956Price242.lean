module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan242

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price242 : chart.good P242 :=
  Cubic.Price.certify chart q242 (by decide) checkedLeft242 checkedRight242

end Spencer.Empirical.A269956
