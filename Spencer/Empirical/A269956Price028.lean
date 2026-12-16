module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan028

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price028 : chart.good P028 :=
  Cubic.Price.certify chart q028 (by decide) checkedLeft028 checkedRight028

end Spencer.Empirical.A269956
