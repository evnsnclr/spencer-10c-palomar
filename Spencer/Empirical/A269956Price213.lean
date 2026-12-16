module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan213

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price213 : chart.good P213 :=
  Cubic.Price.certify chart q213 (by decide) checkedLeft213 checkedRight213

end Spencer.Empirical.A269956
