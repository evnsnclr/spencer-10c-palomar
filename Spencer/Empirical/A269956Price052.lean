module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan052

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price052 : chart.good P052 :=
  Cubic.Price.certify chart q052 (by decide) checkedLeft052 checkedRight052

end Spencer.Empirical.A269956
