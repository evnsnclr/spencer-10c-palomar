module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan097

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price097 : chart.good P097 :=
  Cubic.Price.certify chart q097 (by decide) checkedLeft097 checkedRight097

end Spencer.Empirical.A269956
