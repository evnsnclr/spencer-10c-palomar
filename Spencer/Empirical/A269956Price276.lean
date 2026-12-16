module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan276

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price276 : chart.good P276 :=
  Cubic.Price.certify chart q276 (by decide) checkedLeft276 checkedRight276

end Spencer.Empirical.A269956
