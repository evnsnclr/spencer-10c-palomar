module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan277

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price277 : chart.good P277 :=
  Cubic.Price.certify chart q277 (by decide) checkedLeft277 checkedRight277

end Spencer.Empirical.A269956
