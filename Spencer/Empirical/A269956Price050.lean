module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan050

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price050 : chart.good P050 :=
  Cubic.Price.certify chart q050 (by decide) checkedLeft050 checkedRight050

end Spencer.Empirical.A269956
