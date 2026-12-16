module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan181

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price181 : chart.good P181 :=
  Cubic.Price.certify chart q181 (by decide) checkedLeft181 checkedRight181

end Spencer.Empirical.A269956
