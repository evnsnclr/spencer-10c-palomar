module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From square rounding to any finite number of columns

The classical linear dependence argument replaces a fractional target by
a point with the same row image and at most as many interior coordinates
as rows. Padding the remaining columns with zeros gives a square problem.
No nonemptiness assumption on either index set is needed.
-/

open Finset
noncomputable section
namespace Spencer.Linear

variable {n m : ℕ}

/-- The coordinates still available for a perturbation inside the cube. -/
def interior (z : Fin m → ℝ) : Finset (Fin m) := univ.filter fun j => |z j| < 1

@[simp] theorem mem_interior {z : Fin m → ℝ} {j : Fin m} :
    j ∈ interior z ↔ |z j| < 1 := by simp [interior]

/-- A dependence among the column indices in a large set. Repeated columns
are treated as distinct members of the indexed family. -/
theorem direction (A : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin m)) (hn : n < S.card) :
    ∃ u : Fin m → ℝ, (∀ j, j ∉ S → u j = 0) ∧ (∃ j, u j ≠ 0) ∧
      ∀ i, ∑ j, A i j * u j = 0 := by
  classical
  let col : S → Fin n → ℝ := fun j i => A i j
  have hdep : ¬ LinearIndependent ℝ col := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hle
    exact hn.not_ge hle
  obtain ⟨v,hv,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let u : Fin m → ℝ := Function.extend (Subtype.val : S → Fin m) v 0
  have he (k : S) : u k = v k := Subtype.val_injective.extend_apply v 0 k
  have hz (k : Fin m) (hk : k ∉ S) : u k = 0 := by
    apply Function.extend_apply' (f := (Subtype.val : S → Fin m)) v 0 k
    rintro ⟨k',rfl⟩
    exact hk k'.2
  refine ⟨u,hz,⟨j,by rw [he]; exact hj⟩,?_⟩
  intro i
  have hi := congrFun hv i
  rw [Finset.sum_apply] at hi
  calc
    ∑ k, A i k * u k = ∑ k : S, v k * A i k := by
      symm
      apply Fintype.sum_of_injective (Subtype.val : S → Fin m) Subtype.val_injective
      · intro k hk
        rw [hz k (fun h => hk ⟨⟨k,h⟩,rfl⟩),mul_zero]
      · intro k
        rw [he,mul_comm]
    _ = 0 := by simpa [col] using hi

private def travel (z u : ℝ) : ℝ := ((if 0 < u then 1 else -1) - z) / u

private theorem travel_pos {z u : ℝ} (hz : |z| < 1) (hu : u ≠ 0) : 0 < travel z u := by
  rcases hu.lt_or_gt with h | h
  · rw [travel,if_neg h.not_gt]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (abs_lt.mp hz).1) h
  · rw [travel,if_pos h]
    exact div_pos (sub_pos.mpr (abs_lt.mp hz).2) h

private theorem travel_safe {z u t : ℝ} (hz : |z| ≤ 1) (ht : 0 < t)
    (hle : t ≤ travel z u) : |z + t*u| ≤ 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  rcases lt_trichotomy u 0 with h | h | h
  · rw [travel,if_neg h.not_gt,le_div_iff_of_neg h] at hle
    exact abs_le.mpr ⟨by linarith,by linarith [mul_neg_of_pos_of_neg ht h]⟩
  · simpa [h] using hz
  · rw [travel,if_pos h,le_div_iff₀ h] at hle
    exact abs_le.mpr ⟨by linarith [mul_pos ht h],by linarith⟩

private theorem travel_hits (z : ℝ) {u : ℝ} (hu : u ≠ 0) :
    |z + travel z u * u| = 1 := by
  rw [travel,div_mul_cancel₀ _ hu,add_sub_cancel]
  split <;> simp

/-- Eliminate all but at most n fractional entries, preserving every row exactly. -/
theorem eliminate (A : Matrix (Fin n) (Fin m) ℝ) (z : Fin m → ℝ) (hz : ∀ j, |z j| ≤ 1) :
    ∃ y : Fin m → ℝ, (∀ j, |y j| ≤ 1) ∧ (interior y).card ≤ n ∧
      ∀ i, ∑ j, A i j * y j = ∑ j, A i j * z j := by
  classical
  let P : ℕ → Prop := fun k => ∃ y : Fin m → ℝ, (∀ j, |y j| ≤ 1) ∧
    (∀ i, ∑ j, A i j * y j = ∑ j, A i j * z j) ∧ (interior y).card = k
  have he : ∃ k, P k := ⟨_,z,hz,fun _ => rfl,rfl⟩
  obtain ⟨y,hy,hr,hmin⟩ := Nat.find_spec he
  refine ⟨y,hy,?_,hr⟩
  by_contra! h
  obtain ⟨u,hout,⟨k,hk⟩,hu⟩ := direction A (interior y) h
  let S := univ.filter fun j => u j ≠ 0
  have hS : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  obtain ⟨j,hj,hj'⟩ := S.exists_min_image (fun i => travel (y i) (u i)) hS
  have hj0 := (mem_filter.mp hj).2
  have hjy : j ∈ interior y := by_contra fun h' => hj0 (hout _ h')
  let t := travel (y j) (u j)
  have ht : 0 < t := travel_pos (mem_interior.mp hjy) hj0
  let y' := fun k => y k + t * u k
  have hy' (k : Fin m) : |y' k| ≤ 1 := by
    by_cases hk : u k = 0
    · simpa [y',hk] using hy k
    exact travel_safe (hy k) ht (hj' k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  have hr' (i : Fin n) : ∑ k, A i k * y' k = ∑ k, A i k * z k := by
    calc
      _ = (∑ k, A i k * y k) + t * ∑ k, A i k * u k := by
        rw [Finset.mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun k _ => by unfold y'; ring
      _ = _ := by rw [hu,mul_zero,add_zero,hr]
  have hss : interior y' ⊆ interior y := by
    intro k hk
    by_contra h'
    apply h'
    simpa [y',hout k h'] using hk
  have hlt : (interior y').card < (interior y).card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset hss).mpr ⟨j,hjy,?_⟩
    rw [mem_interior]
    exact (travel_hits (y j) hj0).not_lt
  rw [hmin] at hlt
  exact hlt.not_ge (Nat.find_min' he ⟨y',hy',hr',rfl⟩)


/-- A fixed absolute bound for linear discrepancy in the sign convention. -/
abbrev Bound (n m : ℕ) (D : ℝ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin m) ℝ), (∀ i j, |A i j| ≤ 1) →
    ∀ z : Fin m → ℝ, (∀ j, |z j| ≤ 1) →
      ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ i, |∑ j, A i j * (ε j - z j)| ≤ D

/-- Place the interior coordinates in k slots and fill unused columns with
zero. Lifting the signs fixes every coordinate of the target at an endpoint. -/
theorem pad {k : ℕ} {D : ℝ} (bound : Bound n k D) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (y : Fin m → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (hc : (interior y).card ≤ k) :
    ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - y j)| ≤ D := by
  classical
  let S := interior y
  have hcard : Fintype.card S ≤ Fintype.card (Fin k) := by
    rwa [Fintype.card_fin, Fintype.card_coe]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i =>
    Function.extend e (fun j : S => A i j) 0
  let z : Fin k → ℝ := Function.extend e (fun j : S => y j) (fun _ => 1)
  have hBi (i : Fin n) (j : S) : B i (e j) = A i j :=
    e.injective.extend_apply (fun j : S => A i j) 0 j
  have hBo (i : Fin n) (j : Fin k) (hj : j ∉ Set.range e) : B i j = 0 :=
    Function.extend_apply' (f := e) (fun j : S => A i j) 0 j hj
  have hzi (j : S) : z (e j) = y j :=
    e.injective.extend_apply _ _ j
  have hB (i : Fin n) (j : Fin k) : |B i j| ≤ 1 := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [hBi]
      exact hA _ _
    · simp [hBo i j h]
  have hz (j : Fin k) : |z j| ≤ 1 := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [hzi]
      exact hy _
    · have he : z j = 1 :=
        Function.extend_apply' (f := e) (fun j : S => y j) (fun _ => 1) j h
      simp [he]
  obtain ⟨η,hη,hrow⟩ := bound B hB z hz
  let incl : S → Fin m := Subtype.val
  let ε := Function.extend incl (fun j : S => η (e j)) y
  have hεi (j : S) : ε (incl j) = η (e j) :=
    Subtype.val_injective.extend_apply (fun j : S => η (e j)) y j
  have hεo (j : Fin m) (hj : j ∉ Set.range incl) : ε j = y j :=
    Function.extend_apply' (f := incl) _ _ _ hj
  refine ⟨ε,?_,?_⟩
  · intro j
    by_cases h : j ∈ Set.range incl
    · obtain ⟨j,rfl⟩ := h
      rw [hεi]
      exact hη _
    · rw [hεo _ h]
      apply (abs_eq zero_le_one).mp
      exact (hy j).antisymm (le_of_not_gt fun h' => h ⟨⟨j,mem_interior.mpr h'⟩,rfl⟩)
  · intro i
    let f := fun j : S => A i j * (η (e j) - y j)
    have h₁ : ∑ j : S, f j = ∑ j, A i j * (ε j - y j) := by
      apply Fintype.sum_of_injective incl Subtype.val_injective
      · intro j hj
        rw [hεo _ hj,sub_self,mul_zero]
      · intro j
        rw [hεi]
    have h₂ : ∑ j : S, f j = ∑ j, B i j * (η j - z j) := by
      apply Fintype.sum_of_injective e e.injective
      · intro j hj
        rw [hBo _ _ hj,zero_mul]
      · intro j
        rw [hBi,hzi]
    rw [← h₁,h₂]
    exact hrow i

/-- Square rounding suffices for arbitrary finite numbers of columns. -/
theorem extend {D : ℝ} (sq : Bound n n D) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (z : Fin m → ℝ) (hz : ∀ j, |z j| ≤ 1) :
    ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - z j)| ≤ D := by
  obtain ⟨y,hy,hc,hr⟩ := eliminate A z hz
  obtain ⟨ε,hε,h⟩ := pad sq A hA y hy hc
  refine ⟨ε,hε,fun i => ?_⟩
  simpa only [mul_sub,sum_sub_distrib,hr] using h i

/-- At a fixed number of rows the admissible bounds stabilize once
the number of columns reaches the number of rows. -/
theorem bound_iff {D : ℝ} (hn : n ≤ m) : Bound n m D ↔ Bound n n D := by
  constructor
  · intro hm A ha z hz
    exact pad hm A ha z hz (le_trans (by simpa using card_le_univ (interior z)) hn)
  · exact fun h => extend h


/-- The ordinary vector balancing conclusion follows at the zero target. -/
theorem zero_target {D : ℝ} (sq : Bound n n D) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * ε j| ≤ D := by
  simpa using extend sq A hA (fun _ => 0) (by simp)

/-- Rounding to the binary cube divides the absolute sign bound by two. -/
theorem binary {D : ℝ} (sq : Bound n n D) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (u : Fin m → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1) :
    ∃ b : Fin m → ℝ, (∀ j, b j = 0 ∨ b j = 1) ∧
      ∀ i, |∑ j, A i j * (b j - u j)| ≤ D / 2 := by
  let z := fun j => 2 * u j - 1
  have hz (j : Fin m) : |z j| ≤ 1 := by
    obtain ⟨hl,hr⟩ := hu j
    unfold z
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨ε,hε,hr⟩ := extend sq A hA z hz
  let b := fun j => (ε j + 1) / 2
  refine ⟨b,fun j => ?_,fun i => ?_⟩
  · rcases hε j with h | h
    · right
      unfold b
      rw [h]
      ring
    · left
      unfold b
      rw [h]
      ring
  · have he : ∑ j, A i j * (b j - u j) = (∑ j, A i j * (ε j - z j)) / 2 := by
      rw [div_eq_mul_inv,Finset.sum_mul]
      exact sum_congr rfl fun j _ => by unfold b z; ring
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hr i) (by norm_num)

end Spencer.Linear
