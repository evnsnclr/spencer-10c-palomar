module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan040

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price040 : chart.good P040 :=
  Cubic.Price.certify chart q040 (by decide) checkedLeft040 checkedRight040

end Spencer.Empirical.A269956
