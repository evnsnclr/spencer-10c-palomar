module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan264

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price264 : chart.good P264 :=
  Cubic.Price.certify chart q264 (by decide) checkedLeft264 checkedRight264

end Spencer.Empirical.A269956
