module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan302

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price302 : chart.good P302 :=
  Cubic.Price.certify chart q302 (by decide) checkedLeft302 checkedRight302

end Spencer.Empirical.A269956
