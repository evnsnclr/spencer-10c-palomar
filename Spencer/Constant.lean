module

public import Spencer.Global.Upper
public import Spencer.Lower8
public import Mathlib.Topology.Order.Monotone

@[expose] public section

/-! # The least constant in the square real Spencer problem

The predicate below is written directly with real coordinates, including
both endpoints of the coefficient interval. The set of admissible bounds
is closed since the set of signings of each matrix is finite.
-/

open Set
noncomputable section
namespace Spencer.Problem10c

def admissible : Set ℝ :=
  {K | ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, |A i j| ≤ 1) →
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * ε j| ≤ K * Real.sqrt n}

def C : ℝ := sInf admissible

theorem admissible_closed : IsClosed admissible := by
  have he : admissible = ⋂ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
      (_ : ∀ i j, |A i j| ≤ 1), ⋃ b : Fin n → Bool, ⋂ i,
        {K : ℝ | |∑ j, A i j * (if b j then 1 else -1)| ≤ K * Real.sqrt n} := by
    ext K
    simp only [admissible, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h n A ha
      obtain ⟨ε,hε,hg⟩ := h n A ha
      classical
      let b := fun j => decide (ε j = 1)
      have hb : ∀ j, (if b j then (1:ℝ) else -1) = ε j := by
        intro j
        rcases hε j with h|h <;> norm_num [b,h]
      exact ⟨b,by simpa only [hb] using hg⟩
    · intro h n A ha
      obtain ⟨b,hg⟩ := h n A ha
      exact ⟨fun j => if b j then 1 else -1,fun j => by dsimp; split <;> simp,hg⟩
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem hamming_lower {K : ℝ} (hK : K ∈ admissible) : 5 / Real.sqrt 8 ≤ K := by
  obtain ⟨x,hx,hg⟩ := hK 8 Lower8.witness Lower8.witness_entries
  obtain ⟨i,hi⟩ := Lower8.lower_bound x hx
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 8)]
  simpa using hi.trans (hg i)

theorem admissible_bdd : BddBelow admissible := ⟨_, fun _ => hamming_lower⟩

theorem admissible_2771 : (2771/1000 : ℝ) ∈ admissible := Global.upper2771

theorem least : IsLeast admissible C :=
  ⟨admissible_closed.csInf_mem ⟨_,admissible_2771⟩ admissible_bdd,
    fun _ hk => csInf_le admissible_bdd hk⟩

theorem bounds : 5 / Real.sqrt 8 ≤ C ∧ C ≤ 2771/1000 :=
  ⟨hamming_lower least.1,least.2 admissible_2771⟩

theorem strict_vs_gu : C < 2778/1000 := lt_of_le_of_lt bounds.2 (by norm_num)

end Spencer.Problem10c
