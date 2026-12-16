module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan057

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price057 : chart.good P057 :=
  Cubic.Price.certify chart q057 (by decide) checkedLeft057 checkedRight057

end Spencer.Empirical.A269956
