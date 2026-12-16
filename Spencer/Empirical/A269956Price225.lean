module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan225

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price225 : chart.good P225 :=
  Cubic.Price.certify chart q225 (by decide) checkedLeft225 checkedRight225

end Spencer.Empirical.A269956
