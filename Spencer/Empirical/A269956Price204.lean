module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan204

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price204 : chart.good P204 :=
  Cubic.Price.certify chart q204 (by decide) checkedLeft204 checkedRight204

end Spencer.Empirical.A269956
