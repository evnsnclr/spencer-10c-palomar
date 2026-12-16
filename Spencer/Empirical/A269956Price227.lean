module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan227

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price227 : chart.good P227 :=
  Cubic.Price.certify chart q227 (by decide) checkedLeft227 checkedRight227

end Spencer.Empirical.A269956
