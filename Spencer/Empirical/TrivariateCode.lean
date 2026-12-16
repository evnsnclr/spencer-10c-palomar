module

public import Spencer.Empirical.TrivariatePack

@[expose] public section

/-! # Three-coordinate integer polynomial expressions -/
namespace Spencer.Empirical.Trivariate
open Set Spencer.Global Spencer.Global.Bivar Spencer.Global.Bivar.Packed

structure Code where
  poly : T
  n : ℕ
  m : ℕ
  k : ℕ
  bound : ℤ
  run : Point → ℤ
  height : poly.length ≤ k+1
  fits : Fits2 n m poly
  norm : mass poly ≤ bound
  spec : ∀ A : Point, A.Pos → (run A : ℝ) =
    value poly (A.x/A.y) (A.z/A.w) (A.s/A.t) *
    (A.y:ℝ)^n * (A.w:ℝ)^m * (A.t:ℝ)^k

namespace Code

def scale (a : ℤ) (p : Code) : Code where
  poly := times a p.poly
  n := p.n
  m := p.m
  k := p.k
  bound := |a| * p.bound
  run A := a * p.run A
  height := by rw [length_times]; exact p.height
  fits := p.fits.times a
  norm := by rw [mass_times]; exact mul_le_mul_of_nonneg_left p.norm (abs_nonneg a)
  spec A hA := by rw [Int.cast_mul,p.spec A hA,value_times]; ring

def stretch (p : Code) (n m k : ℕ) (A : Point) : ℤ :=
  p.run A * A.y^(n-p.n) * A.w^(m-p.m) * A.t^(k-p.k)

theorem stretch_spec (p : Code) (n m k : ℕ)
    (hn : p.n ≤ n) (hm : p.m ≤ m) (hk : p.k ≤ k) (A : Point) (hA : A.Pos) :
    (p.stretch n m k A : ℝ) = value p.poly (A.x/A.y) (A.z/A.w) (A.s/A.t) *
      (A.y:ℝ)^n * (A.w:ℝ)^m * (A.t:ℝ)^k := by
  simp only [stretch,Int.cast_mul,Int.cast_pow,p.spec A hA]
  have h1 : (A.y:ℝ)^p.n * (A.y:ℝ)^(n-p.n) = (A.y:ℝ)^n := by rw [← pow_add,Nat.add_sub_of_le hn]
  have h2 : (A.w:ℝ)^p.m * (A.w:ℝ)^(m-p.m) = (A.w:ℝ)^m := by rw [← pow_add,Nat.add_sub_of_le hm]
  have h3 : (A.t:ℝ)^p.k * (A.t:ℝ)^(k-p.k) = (A.t:ℝ)^k := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [← h1,← h2,← h3]
  ring

def add (p q : Code) : Code where
  poly := plus p.poly q.poly
  n := max p.n q.n
  m := max p.m q.m
  k := max p.k q.k
  bound := p.bound+q.bound
  run A := p.stretch (max p.n q.n) (max p.m q.m) (max p.k q.k) A +
    q.stretch (max p.n q.n) (max p.m q.m) (max p.k q.k) A
  height := by rw [len_plus]; have := p.height; have := q.height; omega
  fits := (p.fits.mono (le_max_left _ _) (le_max_left _ _)).plus
    (q.fits.mono (le_max_right _ _) (le_max_right _ _))
  norm := (mass_plus _ _).trans (add_le_add p.norm q.norm)
  spec A hA := by
    rw [Int.cast_add,p.stretch_spec _ _ _ (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) A hA,
      q.stretch_spec _ _ _ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) A hA,value_plus]
    ring

def mul (p q : Code) : Code where
  poly := product p.poly q.poly
  n := p.n+q.n
  m := p.m+q.m
  k := p.k+q.k
  bound := p.bound*q.bound
  run A := p.run A * q.run A
  height := (len_product _ _ q.height).trans (by have := p.height; omega)
  fits := p.fits.product q.fits
  norm := (mass_product _ _).trans
    (mul_le_mul p.norm q.norm (mass_nonneg _) ((mass_nonneg _).trans p.norm))
  spec A hA := by
    rw [Int.cast_mul,p.spec A hA,q.spec A hA,value_product,pow_add,pow_add,pow_add]
    ring

def WideEnough (n m k : ℕ) (p : Code) := p.n ≤ n ∧ p.m ≤ m ∧ p.k ≤ k

instance (n m k : ℕ) (p : Code) : Decidable (WideEnough n m k p) := by
  unfold WideEnough; infer_instance

theorem WideEnough.fits {n m k : ℕ} {p : Code} (h : WideEnough n m k p) :
    Fits2 n m p.poly := p.fits.mono h.1 h.2.1

theorem WideEnough.height {n m k : ℕ} {p : Code} (h : WideEnough n m k p) :
    p.poly.length ≤ k+1 := p.height.trans (Nat.succ_le_succ h.2.2)

def testBound (bits n m k : ℕ) (C : Box) (p : Code) : Bool :=
  decide (WideEnough n m k p ∧
    2 * (p.bound * (C.j+C.j)^(k+1) * C.factor n m) < (↑((2:ℕ)^(bits+1)):ℤ))

def packed (bits n m k : ℕ) (C : Box) (p : Code) : ℕ :=
  let R : ℤ := ↑((2:ℕ)^(bits+1))
  load bits ((m+2)*(n+2)*(k+2)) (p.stretch (n+1) (m+1) (k+1) (C.point n m R))

theorem packed_eq {C : Box} (hC : C.Valid) {p : Code} {bits n m k : ℕ}
    (h : p.testBound bits n m k C = true) :
    WideEnough n m k p ∧ Bounded bits (C.whole n m k p.poly) ∧
    (C.whole n m k p.poly).length = (m+2)*(n+2)*(k+2) ∧
    p.packed bits n m k C = (bias bits (C.whole n m k p.poly)).toNat := by
  let R : ℤ := ↑((2:ℕ)^(bits+1))
  have hR : 0 < R := by unfold R; positivity
  have ⟨hw,hb⟩ := of_decide_eq_true h
  have hl := C.whole_length hw.fits hw.height
  refine ⟨hw,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (C.whole_norm hC hw.fits hw.height p.norm) (by norm_num)) hb,hl,?_⟩
  have he : encode R (C.whole n m k p.poly) =
      p.stretch (n+1) (m+1) (k+1) (C.point n m R) := by
    apply Int.cast_injective (α := ℝ)
    rw [C.whole_encode hC hw.fits hw.height hR,
      p.stretch_spec _ _ _ (hw.1.trans (by omega)) (hw.2.1.trans (by omega))
        (hw.2.2.trans (by omega)) _ (C.point_pos hC _ _ hR)]
  unfold R at he
  simp only [packed,load,bias,quickWeight_eq,hl,← he]

def test (bits n m k : ℕ) (C : Box) (p q r : Code) : Bool :=
  decide C.Valid && p.testBound bits n m k C && q.testBound bits n m k C &&
  r.testBound bits n m k C &&
  tree bits 24 ((m+2)*(n+2)*(k+2)) (p.packed bits n m k C) (q.packed bits n m k C)
    (r.packed bits n m k C)

theorem test_pos {bits n m k : ℕ} {C : Box} {p q r : Code} {u x z w : ℝ}
    (h : test bits n m k C p q r = true)
    (hx : C.Holds u x z) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < mix w (value p.poly u x z) (value q.poly u x z) (value r.poly u x z) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hC,hp⟩,hq⟩,hr⟩,ht⟩ := h
  obtain ⟨hp,hbp,hlp,hep⟩ := packed_eq hC hp
  obtain ⟨hq,hbq,hlq,heq⟩ := packed_eq hC hq
  obtain ⟨hr,hbr,hlr,her⟩ := packed_eq hC hr
  rw [hep,heq,her] at ht
  exact C.whole_pos hC hx hw hp.fits hq.fits hr.fits hp.height hq.height hr.height
    (tree_sound _ hbp hbq hbr hlp hlq hlr ht)

end Code
end Spencer.Empirical.Trivariate
