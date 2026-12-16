module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan183

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price183 : chart.good P183 :=
  Cubic.Price.certify chart q183 (by decide) checkedLeft183 checkedRight183

end Spencer.Empirical.A269956
