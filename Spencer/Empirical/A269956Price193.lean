module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan193

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price193 : chart.good P193 :=
  Cubic.Price.certify chart q193 (by decide) checkedLeft193 checkedRight193

end Spencer.Empirical.A269956
