module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan134

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price134 : chart.good P134 :=
  Cubic.Price.certify chart q134 (by decide) checkedLeft134 checkedRight134

end Spencer.Empirical.A269956
