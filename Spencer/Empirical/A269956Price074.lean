module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan074

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price074 : chart.good P074 :=
  Cubic.Price.certify chart q074 (by decide) checkedLeft074 checkedRight074

end Spencer.Empirical.A269956
