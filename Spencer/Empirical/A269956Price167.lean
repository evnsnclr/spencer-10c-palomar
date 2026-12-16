module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan167

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price167 : chart.good P167 :=
  Cubic.Price.certify chart q167 (by decide) checkedLeft167 checkedRight167

end Spencer.Empirical.A269956
