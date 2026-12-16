module

public import Spencer.Suffix
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# The classical order-eight construction

The simplex code and its complement together give the length-seven Hamming
code. The all-zero eighth column pads it to a square. See Victor Reis's
2023 thesis, page 2, footnote 2, and the supplied witness.py control.
-/
namespace Spencer.Lower8
open Spencer.Suffix

def A : Fin 8 → Fin 8 → ℤ := ![
    ![1, 1, 1, 1, 1, 1, 1, 0],
    ![-1, 1, -1, 1, -1, 1, -1, 0],
    ![1, -1, -1, 1, 1, -1, -1, 0],
    ![-1, -1, 1, 1, -1, -1, 1, 0],
    ![1, 1, 1, -1, -1, -1, -1, 0],
    ![-1, 1, -1, -1, 1, -1, 1, 0],
    ![1, -1, -1, -1, -1, 1, 1, 0],
    ![-1, -1, 1, -1, 1, 1, -1, 0]]

def rows : List (List ℤ) := [
    [1, 1, 1, 1, 1, 1, 1, 0],
    [-1, 1, -1, 1, -1, 1, -1, 0],
    [1, -1, -1, 1, 1, -1, -1, 0],
    [-1, -1, 1, 1, -1, -1, 1, 0],
    [1, 1, 1, -1, -1, -1, -1, 0],
    [-1, 1, -1, -1, 1, -1, 1, 0],
    [1, -1, -1, -1, -1, 1, 1, 0],
    [-1, -1, 1, -1, 1, 1, -1, 0]]

theorem table : rows = List.ofFn (fun i => List.ofFn (A i)) := by rfl

def hits (x r : List ℤ) : Bool :=
  decide (5 ≤ |(List.zipWith (· * ·) r x).sum|)

def missed (x : List ℤ) : Bool := !(rows.any (hits x))

set_option maxHeartbeats 800000 in
theorem no_misses : count missed 8 [] = 0 := by decide +kernel

theorem inside : ∀ i j, |A i j| ≤ 1 := by decide +kernel


theorem hit_word (b : Fin 8 → Bool) :
    ∃ i, 5 ≤ |∑ j, A i j * word b j| := by
  have hc := test_false no_misses b
  simp only [missed, Bool.not_eq_false', List.any_eq_true, table] at hc
  obtain ⟨r, hr, h⟩ := hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact ⟨i, by simpa only [hits, decide_eq_true_eq, zip_ofFn, List.sum_ofFn] using h⟩

noncomputable def witness : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => (A i j : ℝ)

theorem witness_entries : ∀ i j, |witness i j| ≤ 1 := by
  intro i j
  change |(A i j : ℝ)| ≤ 1
  exact_mod_cast inside i j

theorem lower_bound (x : Fin 8 → ℝ) (hx : ∀ j, x j = 1 ∨ x j = -1) :
    ∃ i, 5 ≤ |∑ j, witness i j * x j| := by
  classical
  let b : Fin 8 → Bool := fun j => decide (x j = 1)
  have he : ∀ j, (word b j : ℝ) = x j := by
    intro j
    rcases hx j with h | h <;> norm_num [word, sgn, b, h]
  obtain ⟨i, hi⟩ := hit_word b
  refine ⟨i, ?_⟩
  change 5 ≤ |∑ j, (A i j : ℝ) * x j|
  have h := (Int.cast_le (R := ℝ)).mpr hi
  simpa only [Int.cast_ofNat, Int.cast_abs, Int.cast_sum, Int.cast_mul, he] using h

theorem exists_witness :
    ∃ M : Matrix (Fin 8) (Fin 8) ℝ, (∀ i j, |M i j| ≤ 1) ∧
    ∀ x : Fin 8 → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
      ∃ i, 5 ≤ |∑ j, M i j * x j| :=
  ⟨witness, witness_entries, lower_bound⟩

end Spencer.Lower8
