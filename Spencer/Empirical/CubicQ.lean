module

public import Spencer.Empirical.CubicPanel
public import Spencer.Global.BivarBox

@[expose] public section

/-! # Endpoint tests for the empirical rank price

The certificate permits vanishing prices and saturation of the upper and
terminal bounds. The homogeneous evaluation therefore uses weak inequalities.
-/

open Set
namespace Spencer.Empirical.Cubic.Price
open Spencer.Global.Bivar

private theorem hom_weak (p : B) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpos : ∀ c ∈ p, 0 ≤ ueval c z) : 0 ≤ hom p x y z := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    rw [hom]
    exact add_nonneg
      (mul_nonneg (hpos c (List.mem_cons_self ..)) (pow_nonneg hy _))
      (mul_nonneg hx (ih fun b hb => hpos b (List.mem_cons_of_mem _ hb)))

private theorem weak_Icc (a b d : ℤ) (p : B) (x z : ℝ)
    (hab : a < b) (hd : 0 < d)
    (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d))
    (hc : ∀ c ∈ bern a b d p, 0 ≤ ueval c z) :
    0 ≤ eval p x z := by
  have hab' : 0 < ((b:ℝ)-a) := sub_pos.mpr (by exact_mod_cast hab)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let y := (x*d-a) / ((b:ℝ)-a)
  let w := (b-x*d) / ((b:ℝ)-a)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd').mp hx.1)) hab'.le
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mp hx.2)) hab'.le
  have he : y+w=1 := by unfold y w; field_simp; ring
  have h := hom_weak _ y w z hy hw hc
  have hx' : (a*w+b*y)/d = x := by unfold y w; field_simp; ring
  rw [hom_bern _ _ _ _ _ _ _ he hd',hx'] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hd' _)

def checkWeak (P : Panel) (p : B) : Bool :=
  (bern P.a P.b (P.grid:ℤ) p).all fun c =>
    (fastAux P.e P.f (P.grid:ℤ) c).1.all fun i => decide (0 ≤ i)

private theorem weak_eval {P : Panel} {p : B} {x z : ℝ}
    (hab : P.a < P.b) (hef : P.e < P.f) (hg : 0 < (P.grid:ℤ))
    (h : scope P x z) (hc : checkWeak P p = true) :
    0 ≤ eval p x z := by
  have hx : x ∈ Icc ((P.a:ℝ)/(((P.grid:ℤ):ℤ):ℝ)) ((P.b:ℝ)/(((P.grid:ℤ):ℤ):ℝ)) := by
    simpa using h.1
  have hz : z ∈ Icc ((P.e:ℝ)/(((P.grid:ℤ):ℤ):ℝ)) ((P.f:ℝ)/(((P.grid:ℤ):ℤ):ℝ)) := by
    simpa using h.2
  apply weak_Icc _ _ _ _ _ _ hab hg hx
  intro c hmem
  have ht : (fastAux P.e P.f (P.grid:ℤ) c).1.all (fun i => decide (0 ≤ i)) = true :=
    List.all_eq_true.mp hc c hmem
  rw [← eval_liftX c _ 0]
  apply weak_Icc _ _ _ _ _ _ hef hg hz
  intro q hq
  rw [ueval_zero]
  rw [fastAux_eq] at ht
  have hh : 0 ≤ q.headD 0 := of_decide_eq_true
    (List.all_eq_true.mp ht _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  exact_mod_cast hh

def testEndpoint (P : Panel) (p : Form) : Bool :=
  (checkWeak P p.num && checkWeak P (Form.scalar 4 - p).num) &&
    (decide (P.f < (P.grid:ℤ)) ||
      checkWeak P (zones (Form.scalar 50 * p - Form.scalar 11).num))

def qcheck (P : Panel) : Bool :=
  (decide (P.a < P.b) && decide (P.e < P.f) && decide (0 < (P.grid:ℤ))) &&
    (testEndpoint P P.q₀ && testEndpoint P P.q₁)

private theorem form_weak {p : Form} {x z : ℝ}
    (ht : 0 ≤ eval p.num x z) : 0 ≤ p.val x z :=
  div_nonneg ht (by positivity)

private theorem endpoint {P : Panel} {p : Form} {u ξ : ℝ}
    (hab : P.a < P.b) (hef : P.e < P.f) (hg : 0 < (P.grid:ℤ))
    (h : scope P u ξ) (hc : testEndpoint P p = true) :
    0 ≤ p.val u ξ ∧ p.val u ξ ≤ 4 ∧ (ξ = 1 → 0.22 ≤ p.val u ξ) := by
  simp only [testEndpoint,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  refine ⟨form_weak (weak_eval hab hef hg h hc.1.1), ?_, ?_⟩
  · have hpos := form_weak (weak_eval hab hef hg h hc.1.2)
    simp at hpos
    linarith only [hpos]
  · intro hξ
    rcases hc.2 with hf | ht
    · have hg' : (0:ℝ) < P.grid := by exact_mod_cast hg
      have hf' : (P.f:ℝ) < P.grid := by exact_mod_cast hf
      linarith only [hξ,h.2.2.trans_lt ((div_lt_one hg').mpr hf')]
    · have heval := weak_eval hab hef hg h ht
      rw [eval_zones] at heval
      have hpos := form_weak heval
      rw [hξ]
      simp at hpos
      linarith only [hpos]

theorem qcheck_good (P : Panel) (hc : qcheck P = true) : qgood P := by
  simp only [qcheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  intro u f ξ h hf
  have hl := endpoint hc.1.1.1 hc.1.1.2 hc.1.2 h hc.2.1
  have hh := endpoint hc.1.1.1 hc.1.1.2 hc.1.2 h hc.2.2
  have hw := sub_nonneg.mpr hf.2
  have hz := sub_nonneg.mpr hf.1
  unfold q
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [mul_nonneg hw hl.1,mul_nonneg hz hh.1]
  · nlinarith only [mul_le_mul_of_nonneg_left hl.2.1 hw,
      mul_le_mul_of_nonneg_left hh.2.1 hz]
  · intro hξ
    nlinarith only [mul_le_mul_of_nonneg_left (hl.2.2 hξ) hw,
      mul_le_mul_of_nonneg_left (hh.2.2 hξ) hz]

end Spencer.Empirical.Cubic.Price
