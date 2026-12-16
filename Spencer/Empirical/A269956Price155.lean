module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan155

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price155 : chart.good P155 :=
  Cubic.Price.certify chart q155 (by decide) checkedLeft155 checkedRight155

end Spencer.Empirical.A269956
