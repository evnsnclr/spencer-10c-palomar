module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan139

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price139 : chart.good P139 :=
  Cubic.Price.certify chart q139 (by decide) checkedLeft139 checkedRight139

end Spencer.Empirical.A269956
