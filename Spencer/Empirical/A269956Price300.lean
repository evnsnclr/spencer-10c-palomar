module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan300

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price300 : chart.good P300 :=
  Cubic.Price.certify chart q300 (by decide) checkedLeft300 checkedRight300

end Spencer.Empirical.A269956
