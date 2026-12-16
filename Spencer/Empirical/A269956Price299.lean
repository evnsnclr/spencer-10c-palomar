module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan299

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price299 : chart.good P299 :=
  Cubic.Price.certify chart q299 (by decide) checkedLeft299 checkedRight299

end Spencer.Empirical.A269956
