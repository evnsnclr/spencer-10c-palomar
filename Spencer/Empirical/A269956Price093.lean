module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan093

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price093 : chart.good P093 :=
  Cubic.Price.certify chart q093 (by decide) checkedLeft093 checkedRight093

end Spencer.Empirical.A269956
