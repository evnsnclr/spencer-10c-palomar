module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan131

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price131 : chart.good P131 :=
  Cubic.Price.certify chart q131 (by decide) checkedLeft131 checkedRight131

end Spencer.Empirical.A269956
