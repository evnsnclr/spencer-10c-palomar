module

public import Spencer.Legendre.Margins
public import Spencer.Global.R295.TerminalEnd

@[expose] public section

/-! # Final homogeneous score and the tilt envelope -/
noncomputable section
namespace Spencer.Legendre.Barrier
open Finset Set Global.R295
variable (m : Barrier)

theorem score_round {ι : Type} [Fintype ι] [Nonempty ι] {t : ι → ℝ}
    (ht : ∀ i, m.a ≤ t i) (hs : m.score t < 0.65) :
    (∀ i, m.rule.cutoff < t i) ∧ (∑ i, Real.exp (-m.rule.envelope (t i))) < 0.65 := by
  have hsum := (m.score_lower ht).trans_lt hs
  have he : (0:ℝ) ∈ Icc (-m.E) m.E := ⟨neg_nonpos.mpr m.E_pos.le,m.E_pos.le⟩
  have hh (i : ι) : m.rule.cutoff < t i := by
    by_contra! hf
    have hle := single_le_sum (f := fun j => m.toBase.Y 0 (t j))
      (fun j _ => (m.Y_pos 0 he _ (ht j)).le) (mem_univ i)
    exact (m.stop (t i) ⟨ht i,hf⟩).not_gt (hle.trans_lt hsum)
  exact ⟨hh, (sum_le_sum fun i _ => m.major (t i) (hh i).le).trans_lt hsum⟩

theorem endpoint {n : ℕ} (C : ℝ) (hn : 0 < n) (z : Fin n → ℝ)
    (ht : ∀ i, m.a ≤ margins (C * √Round.gamma)
      (fun j => √(Round.gamma / (n : ℝ)) * z j) i / √(0.65 / (n : ℝ)))
    (hc : m.cost (0.65 / (n : ℝ)) (margins (C * √Round.gamma)
      (fun j => √(Round.gamma / (n : ℝ)) * z j)) < n) :
    (∀ i, m.rule.cutoff < Round.alpha * (C * √(n : ℝ) - z i) ∧
      m.rule.cutoff < Round.alpha * (C * √(n : ℝ) + z i)) ∧
    (∑ i, (Real.exp (-m.rule.cost (C * √(n : ℝ) - z i)) +
      Real.exp (-m.rule.cost (C * √(n : ℝ) + z i)))) < 0.65 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hn' : 0 < (n : ℝ) := by positivity
  unfold cost at hc
  rw [div_lt_iff₀ (by positivity), mul_div_cancel₀ _ hn'.ne'] at hc
  obtain ⟨hu,hs⟩ := m.score_round ht hc
  constructor
  · intro i
    simpa only [margins, Bool.false_eq_true, ↓reduceIte, RankMargin.arg_scaled C _ _ hn',
      RankMargin.arg_scaled_sub C _ _ hn'] using And.intro (hu (false,i)) (hu (true,i))
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← sum_add_distrib] at hs
    simpa only [margins, Bool.false_eq_true, ↓reduceIte, RankMargin.arg_scaled C _ _ hn',
      RankMargin.arg_scaled_sub C _ _ hn', m.rule.scaled] using hs

end Spencer.Legendre.Barrier
