module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan069

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price069 : chart.good P069 :=
  Cubic.Price.certify chart q069 (by decide) checkedLeft069 checkedRight069

end Spencer.Empirical.A269956
