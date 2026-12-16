module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan289

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price289 : chart.good P289 :=
  Cubic.Price.certify chart q289 (by decide) checkedLeft289 checkedRight289

end Spencer.Empirical.A269956
