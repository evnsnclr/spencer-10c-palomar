module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan241

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price241 : chart.good P241 :=
  Cubic.Price.certify chart q241 (by decide) checkedLeft241 checkedRight241

end Spencer.Empirical.A269956
