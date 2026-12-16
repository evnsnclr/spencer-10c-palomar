module

public import Spencer.Global.BivarFast
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

/-!
# Certificates on a rectangular grid

This version supports rational subintervals, independent subdivision in the
outer and inner variables, and exact degree elevation by padding with zeros.
The arithmetic is over integers. `box_pos` is the soundness theorem.
-/
namespace Spencer.Global.Bivar
open Set

def pad (n : ℕ) (q : U) : U := q ++ List.replicate (n-q.length) 0
def padB (n : ℕ) (q : B) : B := q ++ List.replicate (n-q.length) []

theorem eval_pad (n : ℕ) (q : U) (x : ℝ) : ueval (pad n q) x = ueval q x := by
  have h (k : ℕ) (p : U) : ueval (p ++ List.replicate k 0) x = ueval p x := by
    induction p with
    | nil =>
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,ueval] at *; simp [ih]
    | cons a p ih => rw [List.cons_append,ueval,ueval,ih]
  exact h _ _

theorem eval_padB (n : ℕ) (q : B) (u z : ℝ) : eval (padB n q) u z = eval q u z := by
  have h (k : ℕ) (p : B) : eval (p ++ List.replicate k []) u z = eval p u z := by
    induction p with
    | nil =>
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,eval,ueval] at *; simp [ih]
    | cons a p ih => rw [List.cons_append,eval,eval,ih]
  exact h _ _

/-- Closed-interval version of the basic homogeneous certificate. -/
theorem positive_Icc (a b d : ℤ) (p : B) (x z : ℝ)
    (hab : a < b) (hd : 0 < d)
    (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d))
    (hc : ∀ c ∈ bern a b d p, 0 < ueval c z) :
    0 < eval p x z := by
  have hab' : 0 < ((b:ℝ)-a) := sub_pos.mpr (by exact_mod_cast hab)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let y := (x*d-a) / ((b:ℝ)-a)
  let w := (b-x*d) / ((b:ℝ)-a)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd').mp hx.1)) hab'.le
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mp hx.2)) hab'.le
  have he : y+w=1 := by unfold y w; field_simp; ring
  have hpos := positive a b d p y w z hy hw he hd' hc
  have hx' : (a*w+b*y)/d = x := by unfold y w; field_simp; ring
  rwa [hx'] at hpos

theorem fast_pos (a b d : ℤ) (p : U) (x : ℝ) (hab : a < b) (hd : 0 < d)
    (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d)) (hc : fast a b d p = true) :
    0 < ueval p x := by
  rw [fast_eq] at hc
  rw [← eval_liftX p _ 0]
  apply positive_Icc a b d _ x _ hab hd hx
  intro c hmem
  rw [ueval_zero]
  have h : 0 < c.headD 0 := of_decide_eq_true (List.all_eq_true.mp hc c hmem)
  exact_mod_cast h

theorem grid_cover (k : ℕ) (hk : 0 < k) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) k) :
    ∃ i : ℕ, i < k ∧ y ∈ Icc (i : ℝ) ((i:ℝ)+1) := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases h : (n : ℝ) ≤ y
    · exact ⟨n,by omega,h,by simpa using hy.2⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => h (by simpa [e] using hy.1)
    obtain ⟨i,hi,hy'⟩ := ih hn ⟨hy.1,(lt_of_not_ge h).le⟩
    exact ⟨i,by omega,hy'⟩

def grid (k : ℕ) (p : U) : Bool :=
  (List.range k).all fun i => fast i (i+1) k p

theorem grid_pos (k : ℕ) (hk : 0 < k) (p : U) (u : ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) (hc : grid k p = true) : 0 < ueval p u := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hy : u*k ∈ Icc (0:ℝ) k := ⟨mul_nonneg hu.1 hk'.le, by
    simpa using mul_le_mul_of_nonneg_right hu.2 hk'.le⟩
  obtain ⟨i,hi,hl,hh⟩ := grid_cover k hk _ hy
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  apply fast_pos _ _ _ _ u (by omega) (by omega) _ h
  push_cast
  exact ⟨(div_le_iff₀ hk').mpr hl,(le_div_iff₀ hk').mpr hh⟩

def box (m n k : ℕ) (a b d : ℤ) (p : B) : Bool :=
  (bern a b d (padB n (swap p))).all (fun q => grid k (pad m q))

theorem box_pos (m n k : ℕ) (a b d : ℤ) (p : B)
    (hc : box m n k a b d p = true) (hk : 0 < k) (hab : a < b) (hd : 0 < d)
    (u z : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d)) :
    0 < eval p u z := by
  rw [← eval_swap,← eval_padB n]
  apply positive_Icc a b d _ z _ hab hd hz
  intro c hmem
  rw [← eval_pad m]
  exact grid_pos k hk _ u hu (List.all_eq_true.mp hc c hmem)

end Spencer.Global.Bivar
