module

public import Spencer.Empirical.A269956Data

@[expose] public section

/-! The exact initial squared width for the empirical barrier. -/
namespace Spencer.Empirical.A269956
open Spencer.Global.Bivar

theorem eval_xzero (q : B) (x : ℝ) : eval q 0 x = ueval (q.headD []) x := by
  cases q <;> simp [eval,ueval]

theorem start_eq : L lo = 88795912653926/100000000000000 := by
  have he : Lnum.headD [] = [88795912653926] := by decide +kernel
  rw [L,show coord lo = 0 by norm_num [coord],eval_xzero,he]
  norm_num [ueval,D]

end Spencer.Empirical.A269956
