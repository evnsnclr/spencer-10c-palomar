module

public import Spencer.Empirical.A269956RankEval

@[expose] public section

/-! # Soundness of the range and rank checker -/

open Set
namespace Spencer.Empirical.A269956.Check
open Spencer.Global.Bivar Spencer.Global.Bivar.Price

private theorem Bounded {r : Range} {q : Form} {l : List ℤ} {v : ℝ} {I : Region}
    {a : ℝ → ℝ → ℝ} (eq : ∀ t z, q.val (coord t) z = a t z)
    (hc : supported I q r l = true) (hu : coord v ∈ I.set) :
    Wide.Support v h a (unit r.lo) (unit r.hi) := by
  simp only [supported, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  obtain ⟨dl,dh,hl,hh⟩ := hc
  constructor
  · refine ⟨unit r.dl, div_nonneg (by exact_mod_cast dl) (by norm_num), ?_⟩
    intro z hz'
    have hz : z ∈ Icc (cut 0) (cut 10000) := by simpa using hz'
    have h1 := band_pos hl hu hz
    simp [lower,eq] at h1
    linarith only [h1]
  · refine ⟨unit r.dh, div_nonneg (by exact_mod_cast dh) (by norm_num), ?_⟩
    intro z hz'
    have hz : z ∈ Icc (cut 0) (cut 10000) := by simpa using hz'
    have h1 := band_pos hh hu hz
    simp [upper,eq] at h1
    linarith only [h1]

private theorem loss_le {r : Rows} {τ : ℤ} (h : r.loss ≤ 1000000*τ) :
    Wide.loss r.mat ≤ unit τ := by
  have h' : (r.loss : ℝ) ≤ 1000000 * (τ : ℝ) := by exact_mod_cast h
  rw [Rows.loss_eq]
  unfold unit
  linarith only [h']

private theorem strip_of_check {a b : ℤ} {s : Slice} {v : ℝ}
    (hc : check a b s = true) (hu : coord v ∈ Icc (cut a) (cut b)) :
    Wide.Strip lo (59/200) σ σp h hz hzz g gz gzz j jz jzz p pz pzz v := by
  rw [check,Bool.and_eq_true] at hc
  obtain ⟨hc,hr⟩ := hc
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  obtain ⟨hlo,hhi,loss,cf,cs,sg,sj,sp⟩ := hc
  have hu' : coord v ∈ (⟨a,b⟩ : Region).set := hu
  refine ⟨unit s.τ,?_,?_,unit s.f.lo,unit s.f.hi,unit s.e.lo,unit s.e.hi,unit s.m.lo,
    unit s.m.hi,?_,?_,Bounded val_pG sg hu',Bounded val_pJ sj hu',Bounded val_pP sp hu',
    s.rows.mat,s.rows.shift,loss_le loss,?_⟩
  · have h1 := tile_zero cf hu'
    simp [first] at h1
    simpa using le_of_lt h1
  · have h1 := tile_zero cs hu'
    simp [second] at h1
    rw [div_eq_mul_one_div (1-σ v)]
    simpa using le_of_lt h1
  · have h1 : -(200000:ℝ) ≤ (s.f.lo:ℝ) := by exact_mod_cast hlo
    unfold unit
    linarith only [h1]
  · have h1 : (s.f.hi:ℝ) ≤ 800000 := by exact_mod_cast hhi
    unfold unit
    linarith only [h1]
  · simp only [eight,Bool.and_eq_true,and_assoc] at hr
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hr
    intro F hF E hE M hM z hz
    have hz' : z ∈ Icc (cut 0) (cut 10000) := by simpa using hz
    simp only [mem_insert_iff,mem_singleton_iff] at hF hE hM
    rcases hF with rfl|rfl <;> rcases hE with rfl|rfl <;> rcases hM with rfl|rfl
    · exact rank_of_positive (band_pos h0 hu' hz')
    · exact rank_of_positive (band_pos h1 hu' hz')
    · exact rank_of_positive (band_pos h2 hu' hz')
    · exact rank_of_positive (band_pos h3 hu' hz')
    · exact rank_of_positive (band_pos h4 hu' hz')
    · exact rank_of_positive (band_pos h5 hu' hz')
    · exact rank_of_positive (band_pos h6 hu' hz')
    · exact rank_of_positive (band_pos h7 hu' hz')

def Valid (a b : ℤ) : Prop :=
  ∀ v, coord v ∈ Icc (cut a) (cut b) →
    Wide.Strip lo (59/200) σ σp h hz hzz g gz gzz j jz jzz p pz pzz v

theorem Valid.link {a b c : ℤ} (f : Valid a b) (g : Valid b c) :
    Valid a c := by
  intro v hv
  rcases le_total (coord v) (cut b) with h₁|h₁
  · exact f _ ⟨hv.1,h₁⟩
  · exact g _ ⟨h₁,hv.2⟩

theorem scan_valid {a b : ℤ} {s : Slice} {rs : List (ℤ × Slice)}
    (hc : scan b s rs a = true) : Valid a b := by
  induction rs generalizing a with
  | nil =>
    intro v hv
    exact strip_of_check hc hv
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    rw [scan,Bool.and_eq_true] at hc
    exact Valid.link (b := i) (fun _ hu => strip_of_check hc.1 hu) (ih hc.2)

end Spencer.Empirical.A269956.Check
