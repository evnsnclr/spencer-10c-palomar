module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan173

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price173 : chart.good P173 :=
  Cubic.Price.certify chart q173 (by decide) checkedLeft173 checkedRight173

end Spencer.Empirical.A269956
