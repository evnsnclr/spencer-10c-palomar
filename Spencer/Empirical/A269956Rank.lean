module

public import Spencer.Empirical.A269956RankSound
public import Spencer.Empirical.A269956RankCheck

@[expose] public section

/-! # The matrix rank and signed support certificate on all 87 strips -/
open Set
namespace Spencer.Empirical.A269956
open Check

set_option maxHeartbeats 1200000 in
theorem rank_valid : Valid 0 10000 :=
  Valid.link (Valid.link (Valid.link (Valid.link (Valid.link (Valid.link (scan_valid rank000)
    (scan_valid rank001))
    (Valid.link (scan_valid rank002)
    (Valid.link (scan_valid rank003)
    (scan_valid rank004))))
    (Valid.link (Valid.link (scan_valid rank005)
    (scan_valid rank006))
    (Valid.link (scan_valid rank007)
    (Valid.link (scan_valid rank008)
    (scan_valid rank009)))))
    (Valid.link (Valid.link (Valid.link (scan_valid rank010)
    (scan_valid rank011))
    (Valid.link (scan_valid rank012)
    (Valid.link (scan_valid rank013)
    (scan_valid rank014))))
    (Valid.link (Valid.link (scan_valid rank015)
    (Valid.link (scan_valid rank016)
    (scan_valid rank017)))
    (Valid.link (scan_valid rank018)
    (Valid.link (scan_valid rank019)
    (scan_valid rank020))))))
    (Valid.link (Valid.link (Valid.link (Valid.link (scan_valid rank021)
    (scan_valid rank022))
    (Valid.link (scan_valid rank023)
    (Valid.link (scan_valid rank024)
    (scan_valid rank025))))
    (Valid.link (Valid.link (scan_valid rank026)
    (Valid.link (scan_valid rank027)
    (scan_valid rank028)))
    (Valid.link (scan_valid rank029)
    (Valid.link (scan_valid rank030)
    (scan_valid rank031)))))
    (Valid.link (Valid.link (Valid.link (scan_valid rank032)
    (scan_valid rank033))
    (Valid.link (scan_valid rank034)
    (Valid.link (scan_valid rank035)
    (scan_valid rank036))))
    (Valid.link (Valid.link (scan_valid rank037)
    (Valid.link (scan_valid rank038)
    (scan_valid rank039)))
    (Valid.link (scan_valid rank040)
    (Valid.link (scan_valid rank041)
    (scan_valid rank042)))))))
    (Valid.link (Valid.link (Valid.link (Valid.link (Valid.link (scan_valid rank043)
    (scan_valid rank044))
    (Valid.link (scan_valid rank045)
    (Valid.link (scan_valid rank046)
    (scan_valid rank047))))
    (Valid.link (Valid.link (scan_valid rank048)
    (Valid.link (scan_valid rank049)
    (scan_valid rank050)))
    (Valid.link (scan_valid rank051)
    (Valid.link (scan_valid rank052)
    (scan_valid rank053)))))
    (Valid.link (Valid.link (Valid.link (scan_valid rank054)
    (scan_valid rank055))
    (Valid.link (scan_valid rank056)
    (Valid.link (scan_valid rank057)
    (scan_valid rank058))))
    (Valid.link (Valid.link (scan_valid rank059)
    (Valid.link (scan_valid rank060)
    (scan_valid rank061)))
    (Valid.link (scan_valid rank062)
    (Valid.link (scan_valid rank063)
    (scan_valid rank064))))))
    (Valid.link (Valid.link (Valid.link (Valid.link (scan_valid rank065)
    (scan_valid rank066))
    (Valid.link (scan_valid rank067)
    (Valid.link (scan_valid rank068)
    (scan_valid rank069))))
    (Valid.link (Valid.link (scan_valid rank070)
    (Valid.link (scan_valid rank071)
    (scan_valid rank072)))
    (Valid.link (scan_valid rank073)
    (Valid.link (scan_valid rank074)
    (scan_valid rank075)))))
    (Valid.link (Valid.link (Valid.link (scan_valid rank076)
    (scan_valid rank077))
    (Valid.link (scan_valid rank078)
    (Valid.link (scan_valid rank079)
    (scan_valid rank080))))
    (Valid.link (Valid.link (scan_valid rank081)
    (Valid.link (scan_valid rank082)
    (scan_valid rank083)))
    (Valid.link (scan_valid rank084)
    (Valid.link (scan_valid rank085)
    (scan_valid rank086)))))))

theorem rank : Wide.Rank lo (59/200) σ σp h hz hzz g gz gzz j jz jzz p pz pzz := by
  apply Wide.Rank.of_strips
  intro v hv
  apply rank_valid
  rw [Global.Bivar.Price.cut_zero,Global.Bivar.Price.cut_one]
  change lo ≤ v ∧ v ≤ (59:ℝ)/200 at hv
  norm_num [coord,lo,Δ] at hv ⊢
  constructor <;> linarith only [hv.1,hv.2]

end Spencer.Empirical.A269956
