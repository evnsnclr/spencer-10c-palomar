module

public import Spencer.Legendre.A2698642SwitchCheck

@[expose] public section

/-! # The switch from the moving barrier to the terminal price polynomial -/
namespace Spencer.Legendre.A2698642
open Spencer.Empirical.A269956 (coord D L h hnum lo eval_xzero start_eq)
open Spencer.Global.Bivar
open Spencer.Legendre.P15 (a b pc PD pDen)
open Set

theorem ucheck_interval (i j d : ℤ) (q : U) (hc : ucheck i j d q = true)
    (hd : 0 < (d : ℝ)) (hij : (i : ℝ) < j) (x : ℝ)
    (hlo : i ≤ d*x) (hhi : d*x ≤ j) : 0 < ueval q x := by
  let y := (d*x-i) / ((j : ℝ)-i)
  let z := (j-d*x) / ((j : ℝ)-i)
  have h : 0 < ((j : ℝ)-i) := sub_pos.mpr hij
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) h.le
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hhi) h.le
  have he : y+z=1 := by unfold y z; field_simp; ring
  have hpos := ucheck_pos i j d q hc y z hy hz he hd
  have hxe : (i*z+j*y)/d = x := by unfold y z; field_simp; ring
  rwa [hxe] at hpos

theorem eval_switchH (x : ℝ) :
    ueval switchH x = switchHD * h lo (lo*x^2/L lo) := by
  have he : (hnum.headD []).length = 13 := by decide +kernel
  have hm : coord lo = 0 := by norm_num [coord]
  have harg : ueval [0,0,2729657485000] x / ((44397956326963:ℤ):ℝ) =
      lo*x^2/L lo := by
    rw [start_eq]
    norm_num [ueval,lo]
    ring
  rw [switchH,eval_compose _ _ _ _ (by norm_num),he,harg,h,hm,eval_xzero]
  norm_num [switchHD,D]
  ring

theorem eval_switchP (s : ℤ) (x : ℝ) :
    ueval (switchP s) x = switchPD * P15.p (T + s*x) := by
  have he : P15.pnum.length = 32 := by decide +kernel
  have harg : ueval [834845232909,200000000000*s] x / ((847000000000:ℤ):ℝ) = pc (T + s*x) := by
    norm_num [ueval,pc,T,a,b]
    ring
  rw [switchP,eval_compose _ _ _ _ (by norm_num),he,harg,P15.p]
  norm_num [switchPD,pDen,PD]
  ring

theorem eval_joinValue (x : ℝ) :
    ueval joinValue x = switchPD * P15.p b := by
  have hn : P15.pnum.sum = 54038388350 := by decide +kernel
  have h : pc b = 1 := by norm_num [pc,a,b]
  rw [P15.p,h,ueval_one,hn]
  norm_num [ueval,joinValue,switchPD,pDen,PD]

theorem eval_switchTop (x : ℝ) :
    ueval switchTop x = switchScale *
      (β + (1 - β/lo) * h lo (lo*x^2/L lo)) := by
  rw [switchTop,ueval_add,ueval_scale,eval_switchH]
  norm_num [ueval,switchScale,β,lo]
  ring

theorem switch_delta_pos (x t : ℝ) (q : U)
    (he : ueval q x = switchPD * P15.p t) (hpos : 0 < ueval (switchDelta q) x) :
    P15.p (T - x) + P15.p t < β + (1 - β/lo) * h lo (lo*x^2/L lo) := by
  have hm : T + ((-1:ℤ):ℝ)*x = T - x := by simp [sub_eq_add_neg]
  rw [switchDelta,ueval_sub,ueval_scale,ueval_scale,ueval_add,eval_switchTop,
    eval_switchP,hm,he] at hpos
  have hd : 0 < (switchScale:ℝ) * switchPD := by
    norm_num [switchScale,switchHD,switchPD,pDen]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hpos]

/-- The strict inequality controls the two margin contributions at the switch.
The term with increasing argument is frozen at b once T+x reaches b. -/
theorem switch_strict (x : ℝ) (hx : x ∈ Icc (0 : ℝ) H) :
    P15.p (T - x) + P15.p (min b (T+x)) <
      β + (1 - β/lo) * h lo (lo*x^2/L lo) := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  by_cases he : T+x ≤ b
  · rw [min_eq_right he]
    have hp : ueval (switchP 1) x = switchPD * P15.p (T+x) := by
      simpa only [Int.cast_one,one_mul] using eval_switchP 1 x
    refine switch_delta_pos _ _ _ hp
      (ucheck_interval _ _ _ _ switch_check_1 (by norm_num) (by norm_num) x ?_ ?_)
    all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
  · rw [min_eq_left (le_of_not_ge he)]
    by_cases hs2 : x ≤ 21076569973819/20000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_2 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs3 : x ≤ 62014233212357/40000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_3 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs4 : x ≤ 143889559689433/80000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_4 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs5 : x ≤ 61528042528717/32000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_5 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs6 : x ≤ 20468831619269/10000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_6 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs7 : x ≤ 183611746218871/80000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_7 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs8 : x ≤ 20347283948359/8000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_8 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs9 : x ≤ 60798756503257/20000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_9 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs10 : x ≤ 141458606271233/40000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_10 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs11 : x ≤ 585695518349651/160000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_11 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    by_cases hs12 : x ≤ 60555661161437/16000000000000
    · refine switch_delta_pos _ _ _ (eval_joinValue x)
        (ucheck_interval _ _ _ _ switch_check_12 (by norm_num) (by norm_num) x ?_ ?_)
      all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)
    refine switch_delta_pos _ _ _ (eval_joinValue x)
      (ucheck_interval _ _ _ _ switch_check_13 (by norm_num) (by norm_num) x ?_ ?_)
    all_goals (norm_num [T,H,b] at he hx₀ hx₁ ⊢; linarith)

end Spencer.Legendre.A2698642
