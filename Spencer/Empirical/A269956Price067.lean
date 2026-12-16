module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan067

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price067 : chart.good P067 :=
  Cubic.Price.certify chart q067 (by decide) checkedLeft067 checkedRight067

end Spencer.Empirical.A269956
