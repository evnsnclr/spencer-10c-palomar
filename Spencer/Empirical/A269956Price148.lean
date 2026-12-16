module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan148

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price148 : chart.good P148 :=
  Cubic.Price.certify chart q148 (by decide) checkedLeft148 checkedRight148

end Spencer.Empirical.A269956
