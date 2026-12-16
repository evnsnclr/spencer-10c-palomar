module

public import Spencer.Legendre.Minimum
public import Spencer.Legendre.Obstruction
public import Spencer.Legendre.Variation

@[expose] public section

/-! # Local admissibility of the tangent paths -/
open Filter Set Topology Finset Module
noncomputable section
namespace Spencer.Legendre.Barrier
open Global (Jet)

variable {ι X E : Type*} [Fintype ι] [Nonempty ι] (m : Barrier)
  {H : Set X} {V : X → ℝ} {Y : X → ι → ℝ} {lo hi n : ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem no_min (x : X) (hx : m.feasible H V Y lo hi x)
    (hc : m.cost (V x) (Y x) < n)
    (hm : ∀ z, m.feasible H V Y lo hi z → m.cost (V x) (Y x) ≤ m.cost (V z) (Y z))
    (hlo : 0 < lo) (hlt : lo < V x) (g : E) (b : ι → E)
    (hN : 0 < (finrank ℝ E : ℝ) - 1 - n*V x)
    (hd : d*(1+n*V x) ≤ (finrank ℝ E : ℝ) - 1 - n*V x)
    (hb : ∀ i, ‖b i‖^2 ≤ (finrank ℝ E : ℝ) - 1 - n*V x)
    (step : ∀ w : E, ∃ f : ℝ → X, f 0 = x ∧ (∀ᶠ t in 𝓝 0, f t ∈ H) ∧
      Jet (fun t => V (f t)) (inner ℝ g w) (-2 * ‖w‖ ^ 2) ∧
      ∀ i t, Y (f t) i = Y x i + t * inner ℝ (b i) w) :
    False := by
  have hpos := hlo.trans hlt
  apply m.obstruction (m.divided hlo hx) ((div_lt_iff₀ hpos).mp hc) g b hN hd hb
  intro w hw hw'
  by_cases h0 : w = 0
  · simp [h0]
  obtain ⟨f,hf,hH,hJ,hY⟩ := step w
  rw [hw] at hJ
  have hM := hJ.localMax (mul_neg_of_neg_of_pos (by norm_num)
    (pow_pos (norm_pos_iff.mpr h0) 2))
  have hv : ∀ᶠ t in 𝓝 0, V (f t) ∈ Icc lo hi ∧ V (f t) ≤ V x := by
    have hl : lo < V (f 0) := by rwa [hf]
    filter_upwards [hJ.continuous.eventually (lt_mem_nhds hl), hM] with t ht hm'
    change V (f t) ≤ V (f 0) at hm'
    rw [hf] at hm'
    exact ⟨⟨le_of_lt ht, hm'.trans hx.2.1.2⟩,hm'⟩
  have hy (i : ι) : ∀ᶠ t in 𝓝 0, m.a*√(V (f t)) ≤ Y (f t) i := by
    rcases (hx.2.2 i).eq_or_lt with he|hi
    · have hfix := hw' i ((div_eq_iff (Real.sqrt_pos.mpr hpos).ne').mpr he.symm)
      filter_upwards [hv] with t ht
      rw [hY,hfix,mul_zero,add_zero,← he]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) m.a_pos.le
    have h₁ : ContinuousAt (fun t => m.a*√(V (f t))) 0 :=
      continuousAt_const.mul hJ.continuous.sqrt
    have h₂ : ContinuousAt (fun t => Y (f t) i) 0 := by simp_rw [hY]; fun_prop
    exact (Tendsto.eventually_lt h₁.tendsto h₂.tendsto (by rwa [hf])).mono fun _ h => h.le
  have hf' : ∀ᶠ t in 𝓝 0, m.feasible H V Y lo hi (f t) := by
    filter_upwards [hH,hv,eventually_all.mpr hy] with t ha hb hc
    exact ⟨ha,hb.1,hc⟩
  have hbase : 0 < V (f 0) := by rwa [hf]
  have hrow (t : ℝ) : Y (f t) = (fun i => Y x i + t * inner ℝ (b i) w) :=
    funext fun i => hY i t
  have hvar := m.variation (V:=fun t => V (f t)) (y:=Y x)
    (a:=fun i => inner ℝ (b i) w) hbase hJ
    (by rw [hf]; exact m.divided hlo hx)
    (by
      filter_upwards [hf'] with t ht
      intro i
      simpa only [hY] using m.divided hlo ht i)
    (by
      filter_upwards [hf'] with t ht
      simp only [hf,zero_mul,add_zero,← hrow t]
      exact hm (f t) ht)
  simpa only [hf] using hvar

end Spencer.Legendre.Barrier
