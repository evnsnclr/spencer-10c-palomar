module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan191

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price191 : chart.good P191 :=
  Cubic.Price.certify chart q191 (by decide) checkedLeft191 checkedRight191

end Spencer.Empirical.A269956
