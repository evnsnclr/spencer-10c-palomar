module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan002

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price002 : chart.good P002 :=
  Cubic.Price.certify chart q002 (by decide) checkedLeft002 checkedRight002

end Spencer.Empirical.A269956
