module

public import Spencer.Legendre.Interior
public import Spencer.Legendre.Margins
public import Spencer.Linear.Descent

@[expose] public section

/-! # Terminal descent with one empirical moment and a displacement -/
open Set Finset Module
noncomputable section
namespace Spencer.Legendre.Barrier
open Global.R295

variable {n : ℕ} (m : Barrier) (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ)
  (u : Fin n → ℝ) (c : ℝ)

theorem dimension (x : Fin n → ℝ) (hn : 0 < n) (hx : x ∈ cube n) :
    d*(1+n*R.value x) ≤ (finrank ℝ (Profile.Space x) : ℝ)-1-n*R.value x := by
  have hmin : (finrank ℝ (Profile.Space x) : ℝ) * (1 - 0.295) ≤
      (finrank ℝ (Profile.Space x) : ℝ) - 1 - n * R.value x := by
    rw [R.accounting x hn hx,finrank_euclideanSpace]
    have h : (∑ _j : Profile.Active x, (1 - 0.295 : ℝ)) ≤
        ∑ j : Profile.Active x, (1 - R.ρ (x j)) :=
      sum_le_sum fun j _ => sub_le_sub_left (R.bound (x j) (hx j)) 1
    simpa only [sum_const,card_univ,nsmul_eq_mul] using h
  unfold d
  linarith only [hmin]

theorem descend {lo hi : ℝ} (hn : 0 < n) (ha : ∀ i j, |A i j| ≤ 1)
    (hlo : 0 < lo)
    (h₀ : ∃ z ∈ cube n, R.value z ∈ Icc lo hi ∧
      (∀ i, m.a ≤ margins c (shifted A u z) i / √(R.value z)) ∧
      m.cost (R.value z) (margins c (shifted A u z)) < n) :
    ∃ x ∈ cube n, R.value x = lo ∧
      (∀ i, m.a ≤ margins c (shifted A u x) i / √lo) ∧
      m.cost lo (margins c (shifted A u x)) < n := by
  have : NeZero n := ⟨hn.ne'⟩
  let Y := fun x => margins c (shifted A u x)
  have hy (i : Bool × Fin n) : Continuous (fun x => Y x i) := by
    rcases i with ⟨_|_,i⟩
    · exact continuous_const.sub (cont_shifted A u i)
    · exact continuous_const.add (cont_shifted A u i)
  obtain ⟨z,hz,hv,ho,hc⟩ := h₀
  have hf : m.feasible (cube n) R.value Y lo hi z :=
    ⟨hz,hv,fun i => (le_div_iff₀ (Real.sqrt_pos.mpr (hlo.trans_le hv.1))).mp (ho i)⟩
  obtain ⟨x,hx,hs,hm⟩ := m.min_exists hlo (cube_compact n) R.cont_value hy ⟨z,hf,hc⟩
  let b : Bool × Fin n → Profile.Space x :=
    fun i => if i.1 then R.vec A x i.2 else -(R.vec A x i.2)
  have he : R.value x = lo := by
    apply le_antisymm _ hx.2.1.1
    by_contra! hlt
    apply m.no_min x hx hs hm hlo hlt (R.grad x) b
      (R.positive_budget x hn hx.1 (hlo.trans hlt)) (dimension R x hn hx.1)
    · rintro ⟨_|_,i⟩ <;> simpa [b] using R.vec_budget A x hn hx.1 ha i
    intro w
    refine ⟨R.line x w, by ext; simp [Profile.line], R.line_cube x hx.1 w,
      R.line_value x hn hx.1 w,?_⟩
    rintro ⟨_|_,i⟩ t <;>
      simp [Y,b,margins,line_shifted,inner_neg_left] <;> ring
  exact ⟨x,hx.1,he,by rw [← he]; exact m.divided hlo hx,by rw [← he]; exact hs⟩

end Spencer.Legendre.Barrier
