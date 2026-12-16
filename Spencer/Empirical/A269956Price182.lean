module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan182

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price182 : chart.good P182 :=
  Cubic.Price.certify chart q182 (by decide) checkedLeft182 checkedRight182

end Spencer.Empirical.A269956
