module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan008

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price008 : chart.good P008 :=
  Cubic.Price.certify chart q008 (by decide) checkedLeft008 checkedRight008

end Spencer.Empirical.A269956
