module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan039

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price039 : chart.good P039 :=
  Cubic.Price.certify chart q039 (by decide) checkedLeft039 checkedRight039

end Spencer.Empirical.A269956
