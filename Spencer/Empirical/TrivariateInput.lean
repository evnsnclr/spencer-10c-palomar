module

public import Spencer.Empirical.TrivariateCode

@[expose] public section

/-! # Composition with either affine parametrization of a row interval -/
namespace Spencer.Empirical.Trivariate
open Spencer.Global Spencer.Global.Bivar Spencer.Global.Bivar.Packed

inductive Mode where
  | plain
  | left
  | right
deriving DecidableEq

namespace Mode

def extra : Mode → ℕ
  | .plain => 0
  | _ => 1

noncomputable def arg (M : Mode) (x z : ℝ) : ℝ :=
  match M with
  | .plain => x
  | .left => x*z
  | .right => x+(1-x)*z

def atom : Mode → T
  | .plain => [[[0,1]]]
  | .left => [[],[[0,1]]]
  | .right => [[[0,1]],[[1,-1]]]

def num (M : Mode) (A : Point) : ℤ :=
  match M with
  | .plain => A.z
  | .left => A.z*A.s
  | .right => A.z*A.t+(A.w-A.z)*A.s

def den (M : Mode) (A : Point) := A.w*A.t^M.extra

variable (M : Mode)

theorem den_pos {A : Point} (h : A.Pos) : 0 < M.den A :=
  mul_pos h.2.1 (pow_pos h.2.2 _)

theorem div_arg {A : Point} (h : A.Pos) :
    (M.num A:ℝ)/M.den A = M.arg (A.z/A.w) (A.s/A.t) := by
  have hw : 0 < (A.w:ℝ) := by exact_mod_cast h.2.1
  have ht : 0 < (A.t:ℝ) := by exact_mod_cast h.2.2
  cases M <;> simp only [num,den,arg,extra] <;> push_cast <;> field_simp

theorem value_atom (u x z : ℝ) : value M.atom u x z = M.arg x z := by
  cases M <;> simp [value,atom,eval,ueval,arg] <;> ring

theorem mass_atom : mass M.atom ≤ 3 := by cases M <;> decide
theorem height_atom : M.atom.length ≤ M.extra+1 := by cases M <;> decide
theorem fits_atom : Fits2 0 1 M.atom := by cases M <;> simp [Fits2,atom,Fits]

def compose : T → B → T
  | _, [] => []
  | a, c::p => plus [liftX c] (product (compose a p) a)

theorem value_compose (p : B) (u x z : ℝ) :
    value (compose M.atom p) u x z = eval p (M.arg x z) u := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [compose,value_plus,value_product,M.value_atom,ih,value,eval_liftX,value,eval]
    ring

theorem total_lift (p : U) : total (liftX p) = norm p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change norm [c] + total (liftX p) = _
    simp [norm,ih]

theorem mass_compose (p : B) : mass (compose M.atom p) ≤ total p * 3^p.length := by
  induction p with
  | nil => simp [compose,mass,total]
  | cons c p ih =>
    rw [compose,total,List.length_cons,add_mul]
    apply (mass_plus _ _).trans
    apply add_le_add
    · simp only [mass,total_lift,add_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by decide))
    · rw [pow_succ,← mul_assoc]
      exact (mass_product _ _).trans
        (mul_le_mul ih M.mass_atom (mass_nonneg _) ((mass_nonneg _).trans ih))

theorem height_compose {p : B} {m : ℕ} (hp : p.length ≤ m+1) :
    (compose M.atom p).length ≤ m*M.extra+1 := by
  induction p generalizing m with
  | nil => simp [compose]
  | cons c p ih =>
    rw [compose,len_plus]
    apply max_le (by simp)
    cases m with
    | zero =>
      have he : p = [] := by simpa using hp
      simp [he,compose,product]
    | succ m =>
      rw [Nat.succ_mul]
      have := ih (m:=m) (by simpa using hp)
      exact (len_product _ _ M.height_atom).trans (by omega)

theorem fits_compose {p : B} {n m : ℕ} (hp : p.length ≤ m+1) (hw : Fits (n+1) p) :
    Fits2 n m (compose M.atom p) := by
  induction p generalizing m with
  | nil => simp [compose,Fits2]
  | cons c p ih =>
    rw [compose]
    apply Fits2.plus
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨by simpa [liftX] using hw c (by simp),?_⟩
      intro v hv
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      simp
    · cases m with
      | zero =>
        have he : p = [] := by simpa using hp
        simp [he,compose,product,Fits2]
      | succ m =>
        have ht := ih (m:=m) (by simpa using hp) (fun a ha => hw a (by simp [ha]))
        exact ht.product M.fits_atom

def horner (x y : ℤ) : ℕ → U → ℤ
  | _, [] => 0
  | 0, a::_ => a
  | n+1, a::p => a*y^(n+1) + x*horner x y n p

theorem horner_eval (x y : ℤ) (hy : 0 < y) (n : ℕ) (p : U) (h : p.length ≤ n+1) :
    (horner x y n p : ℝ) = ueval p (x/y) * (y:ℝ)^n := by
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  induction p generalizing n with
  | nil => cases n <;> simp [horner,ueval]
  | cons a p ih =>
    cases n with
    | zero =>
      have he : p = [] := by simpa using h
      simp [he,horner,ueval]
    | succ n =>
      rw [horner,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,ih n (by simpa using h),
        ueval,pow_succ]
      field_simp

theorem horner_map (x y : ℤ) (hy : 0 < y) {n : ℕ} {p : B} (h : Fits (n+1) p) (u : ℝ) :
    ueval (p.map (horner x y n)) u = eval p u (x/y) * (y:ℝ)^n := by
  induction p with
  | nil => simp [ueval,eval]
  | cons a p ih =>
    rw [List.map_cons,ueval,horner_eval x y hy _ a (h a (by simp)),
      ih (fun c hc => h c (by simp [hc])),eval]
    ring

def code (p : B) : Code where
  poly := compose M.atom p
  n := width p - 1
  m := p.length - 1
  k := (p.length-1)*M.extra
  bound := total p * 3^p.length
  run A :=
    horner (M.num A) (M.den A) (p.length-1) (p.map (horner A.x A.y (width p - 1)))
  height := M.height_compose (by omega)
  fits := M.fits_compose (by omega) ((fits_width p).mono (by omega))
  norm := M.mass_compose p
  spec A hA := by
    rw [horner_eval _ _ (M.den_pos hA) _ _ (by simp; omega),
      horner_map _ _ hA.1 ((fits_width p).mono (show width p ≤ width p - 1 + 1 by omega)),
      M.div_arg hA,M.value_compose,den,Int.cast_mul,Int.cast_pow,mul_pow,
      ← pow_mul,mul_comm M.extra]
    ring

def input (p : B) := M.code (swap p)

theorem value_input (p : B) (u x z : ℝ) :
    value (M.input p).poly u x z = eval p u (M.arg x z) := by
  change value (compose M.atom (swap p)) _ _ _ = _
  rw [M.value_compose,eval_swap]

end Mode
end Spencer.Empirical.Trivariate
