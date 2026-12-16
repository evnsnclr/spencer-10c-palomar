module

public import Spencer.Legendre.P15Checks
public import Spencer.Legendre.P15Deriv

@[expose] public section

/-! # Conversion from homogeneous tests to positivity on real intervals -/

namespace Spencer.Legendre.P15
open Global.Bivar Set

lemma positive_cert (t : ℝ) (ht : t ∈ Icc a b) :
    0 < ueval pnum (pc t) := by
  by_cases h0 : pc t ≤ 1/2
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ positive_check0
    norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
    constructor <;> linarith
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ positive_check1
  norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
  constructor <;> linarith

lemma negative_cert (t : ℝ) (ht : t ∈ Icc a b) :
    0 < ueval (uscale (-1) (ud pnum)) (pc t) := by
  by_cases h0 : pc t ≤ 1/2
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ negative_check0
    norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
    constructor <;> linarith
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ negative_check1
  norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
  constructor <;> linarith

lemma charge_cert (t : ℝ) (ht : t ∈ Icc a l) :
    0 < ueval Jnum (pc t) := by
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ charge_check0
  norm_num [mem_Icc,pc,a,b,l] at ht ⊢
  constructor <;> linarith

lemma lower_cert (t : ℝ) (ht : t ∈ Icc a l) :
    0 < ueval lowerNum (pc t) := by
  by_cases h0 : pc t ≤ 223/1694
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ lower_check0
    norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
    constructor <;> linarith
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ lower_check1
  norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
  constructor <;> linarith

lemma upper_cert (t : ℝ) (ht : t ∈ Icc a l) :
    0 < ueval upperNum (pc t) := by
  by_cases h0 : pc t ≤ 223/1694
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ upper_check0
    norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
    constructor <;> linarith
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ upper_check1
  norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
  constructor <;> linarith

lemma margin_cert (t : ℝ) (ht : t ∈ Icc a l) :
    0 < ueval marginNum (pc t) := by
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ margin_check0
  norm_num [mem_Icc,pc,a,b,l] at ht ⊢
  constructor <;> linarith

lemma dual_cert (t : ℝ) (ht : t ∈ Icc a l) :
    0 < ueval residual (pc t) := by
  by_cases h0 : pc t ≤ 223/6776
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check0
    norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
    constructor <;> linarith
  by_cases h1 : pc t ≤ 669/13552
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check1
    norm_num [mem_Icc,pc,a,b,l] at ht h0 h1 ⊢
    constructor <;> linarith
  by_cases h2 : pc t ≤ 892/13552
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check2
    norm_num [mem_Icc,pc,a,b,l] at ht h0 h1 h2 ⊢
    constructor <;> linarith
  by_cases h3 : pc t ≤ 446/3388
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check3
    norm_num [mem_Icc,pc,a,b,l] at ht h0 h1 h2 h3 ⊢
    constructor <;> linarith
  by_cases h4 : pc t ≤ 2007/13552
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check4
    norm_num [mem_Icc,pc,a,b,l] at ht h0 h1 h2 h3 h4 ⊢
    constructor <;> linarith
  by_cases h5 : pc t ≤ 2230/13552
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check5
    norm_num [mem_Icc,pc,a,b,l] at ht h0 h1 h2 h3 h4 h5 ⊢
    constructor <;> linarith
  by_cases h6 : pc t ≤ 1338/6776
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check6
    norm_num [mem_Icc,pc,a,b,l] at ht h0 h1 h2 h3 h4 h5 h6 ⊢
    constructor <;> linarith
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ dual_check7
  norm_num [mem_Icc,pc,a,b,l] at ht h0 h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith

lemma stop_cert (t : ℝ) (ht : t ∈ Icc a 1.533) :
    0 < ueval stopNum (pc t) := by
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ stop_check0
  norm_num [mem_Icc,pc,a,b,l] at ht ⊢
  constructor <;> linarith

lemma majorLeft_cert (t : ℝ) (ht : t ∈ Icc 1.533 l) :
    0 < ueval (majorNum yNum uDen) (pc t) := by
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ majorLeft_check0
  norm_num [mem_Icc,pc,a,b,l] at ht ⊢
  constructor <;> linarith

lemma majorRight_cert (t : ℝ) (ht : t ∈ Icc l b) :
    0 < ueval (majorNum pnum pDen) (pc t) := by
  by_cases h0 : pc t ≤ 535/847
  · apply fast_pos _ _ _ _ _ (by decide) (by decide) _ majorRight_check0
    norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
    constructor <;> linarith
  apply fast_pos _ _ _ _ _ (by decide) (by decide) _ majorRight_check1
  norm_num [mem_Icc,pc,a,b,l] at ht h0 ⊢
  constructor <;> linarith

end Spencer.Legendre.P15
