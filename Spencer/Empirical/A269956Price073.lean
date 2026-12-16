module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan073

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price073 : chart.good P073 :=
  Cubic.Price.certify chart q073 (by decide) checkedLeft073 checkedRight073

end Spencer.Empirical.A269956
