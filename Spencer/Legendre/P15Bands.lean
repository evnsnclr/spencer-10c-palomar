module

public import Spencer.Legendre.P15Rank
public import Spencer.Legendre.P15Rates

@[expose] public section

/-! # The normalized empirical variable and the cutoff intervals -/
namespace Spencer.Legendre.P15
open Spencer.Closing hiding Base Barrier center d
open Set Global.Bivar

lemma ray_val (l r : ℤ) (n : ℕ) (h : 0 < n) (x z : ℝ) :
    (ray l r n h).val x z = ((l:ℝ) + z*((r:ℝ)-l))/n := by
  change eval [[l,r-l]] x z / (n:ℝ) = _
  simp [eval,ueval]

lemma step_val (i : ℕ) (x z : ℝ) : (step i).val x z = (i:ℝ) / 1000 := by
  change eval [[(i:ℤ)]] x z / ((1000:ℕ):ℝ) = _
  simp [eval,ueval]

lemma middle_ready (p : Rates ℝ) (δ : ℝ)
    (hδ : δ ∈ Icc p.u p.v) (hf : 0 < p.f)
    (hl : 0 ≤ p.a + p.f * p.u) (hh : p.a + p.f * p.v ≤ 1) :
    Region.middle.ready p δ := by
  refine ⟨hδ,hf,?_,?_⟩
  · exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ.1 hf.le))
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ.2 hf.le)) hh

variable {z δ : ℝ}

lemma chosen_low (hδ : 0 < δ ∧ δ ≤ 485/1000) :
    Chosen .low rlow z δ := by
  constructor
  · intro x
    simp only [rlow,Rates.val,step_val,ray_val]
  · refine ⟨?_,?_,?_⟩
    · simpa only [Region.inside,rlow,Rates.val,step_val,Nat.cast_ofNat] using hδ
    · norm_num [Region.good,rlow,Rates.val,ray_val]
    · norm_num [Rates.eta,rlow,Rates.val,ray_val,Set.mem_Icc]

lemma chosen_m0 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (485/1000) (554/1000)) :
    Chosen .middle rm0 z δ := by
  constructor
  · intro x
    simp only [rm0,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm0,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm0,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m1 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (554/1000) (615/1000)) :
    Chosen .middle rm1 z δ := by
  constructor
  · intro x
    simp only [rm1,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm1,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm1,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m2 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (615/1000) (669/1000)) :
    Chosen .middle rm2 z δ := by
  constructor
  · intro x
    simp only [rm2,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm2,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm2,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m3 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (669/1000) (718/1000)) :
    Chosen .middle rm3 z δ := by
  constructor
  · intro x
    simp only [rm3,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm3,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm3,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m4 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (718/1000) (765/1000)) :
    Chosen .middle rm4 z δ := by
  constructor
  · intro x
    simp only [rm4,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm4,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm4,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m5 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (765/1000) (827/1000)) :
    Chosen .middle rm5 z δ := by
  constructor
  · intro x
    simp only [rm5,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm5,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm5,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m6 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (827/1000) (931/1000)) :
    Chosen .middle rm6 z δ := by
  constructor
  · intro x
    simp only [rm6,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm6,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm6,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m7 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (931/1000) (1110/1000)) :
    Chosen .middle rm7 z δ := by
  constructor
  · intro x
    simp only [rm7,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm7,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm7,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m8 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (1110/1000) (1320/1000)) :
    Chosen .middle rm8 z δ := by
  constructor
  · intro x
    simp only [rm8,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm8,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm8,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_m9 (hz : z ∈ Icc (0:ℝ) 1) (hδ : δ ∈ Icc (1320/1000) (1630/1000)) :
    Chosen .middle rm9 z δ := by
  constructor
  · intro x
    simp only [rm9,Rates.val,step_val,ray_val]
  · apply middle_ready
    · simpa only [rm9,Rates.val,step_val,Nat.cast_ofNat] using hδ
    all_goals
      norm_num [rm9,Rates.val,step_val,ray_val]
      linarith only [hz.1,hz.2]

lemma chosen_high (hz : z ∈ Icc (0:ℝ) 1) (hδ : 1630/1000 ≤ δ) :
    Chosen .high rhigh z δ := by
  constructor
  · intro x
    simp only [rhigh,Rates.val,step_val,ray_val]
  · refine ⟨?_,?_,?_⟩
    · simpa only [Region.inside,rhigh,Rates.val,step_val,Nat.cast_ofNat] using hδ
    · norm_num [Region.good,rhigh,Rates.val,ray_val]
    · norm_num [Rates.eta,rhigh,Rates.val,ray_val,Set.mem_Icc]
      constructor <;> linarith only [hz.1,hz.2]

end Spencer.Legendre.P15
