module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan065

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price065 : chart.good P065 :=
  Cubic.Price.certify chart q065 (by decide) checkedLeft065 checkedRight065

end Spencer.Empirical.A269956
