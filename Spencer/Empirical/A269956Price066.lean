module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan066

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price066 : chart.good P066 :=
  Cubic.Price.certify chart q066 (by decide) checkedLeft066 checkedRight066

end Spencer.Empirical.A269956
