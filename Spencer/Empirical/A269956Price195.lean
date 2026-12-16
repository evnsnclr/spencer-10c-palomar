module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan195

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price195 : chart.good P195 :=
  Cubic.Price.certify chart q195 (by decide) checkedLeft195 checkedRight195

end Spencer.Empirical.A269956
