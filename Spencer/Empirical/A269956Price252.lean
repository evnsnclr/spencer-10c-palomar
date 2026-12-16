module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan252

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price252 : chart.good P252 :=
  Cubic.Price.certify chart q252 (by decide) checkedLeft252 checkedRight252

end Spencer.Empirical.A269956
