module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan109

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price109 : chart.good P109 :=
  Cubic.Price.certify chart q109 (by decide) checkedLeft109 checkedRight109

end Spencer.Empirical.A269956
