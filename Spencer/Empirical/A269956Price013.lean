module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan013

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price013 : chart.good P013 :=
  Cubic.Price.certify chart q013 (by decide) checkedLeft013 checkedRight013

end Spencer.Empirical.A269956
