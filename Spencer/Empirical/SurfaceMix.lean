module

public import Spencer.Empirical.TrivariateFast
public import Mathlib.Data.List.GetD

@[expose] public section

/-! # Arbitrarily many tensor coefficient streams

A positive linear combination at each Bernstein control has positive
value on the entire box. We index the streams by an arbitrary type.
The linear functional can have signed coefficients. -/
namespace Spencer.Empirical.Surface

open Set Spencer.Global Spencer.Global.Bivar Spencer.Global.Bivar.Packed
open Spencer.Empirical.Trivariate

structure Blend (ι : Type) where
  run : (ι → ℝ) → ℝ
  linear : ∀ a b : ι → ℝ, ∀ x y : ℝ,
    run (fun i => a i * x + y * b i) = run a * x + y * run b

namespace Blend

variable {ι α : Type} (B₀ : Blend ι)

theorem scaling (a : ι → ℝ) (x : ℝ) :
    B₀.run (fun i => x * a i) = x * B₀.run a := by
  simpa only [mul_zero,zero_add] using B₀.linear a a 0 x

theorem zero : B₀.run (fun _ => 0) = 0 := by
  simpa only [zero_mul] using B₀.scaling (fun _ => 0) 0

theorem step (f : α → ℝ) (d : α) (x y : ℝ) (n : ℕ) (p : List α)
    (hp : p.length = n+1) :
    folded f x y p = f (p.getD 0 d)*y^n+x*folded f x y p.tail := by
  cases p with
  | nil => simp at hp
  | cons a p => simp [folded,show p.length=n by simpa using hp]

theorem tail_at (p : List α) (d : α) (j : ℕ) :
    p.tail.getD j d = p.getD (j+1) d := by
  cases p <;> simp

theorem positive (f : α → ℝ) (d : α) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1) {n : ℕ} (p : ι → List α)
    (hl : ∀ i, (p i).length=n+1)
    (hp : ∀ j < n+1, 0 < B₀.run (fun i => f ((p i).getD j d))) :
    0 < B₀.run (fun i => folded f x y (p i)) := by
  induction n generalizing p with
  | zero =>
    have ht (i : ι) : folded f x y (p i) = f ((p i).getD 0 d) := by
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (hl i)
      simp [ha,folded]
    simp only [ht]
    exact hp _ (by omega)
  | succ n ih =>
    have hp₀ := hp 0 (by omega)
    have hp₁ := ih (fun i => (p i).tail) (by intro i; simp [hl]) (by
      intro j hj
      simp only [tail_at]
      exact hp _ (by omega))
    simp only [fun i => step f d x y (n+1) (p i) (hl i),B₀.linear]
    rcases hx.eq_or_lt with h|h
    · have hy' : y=1 := by linarith
      simpa [← h,hy'] using hp₀
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg hp₀.le (pow_nonneg hy _)) (mul_pos h hp₁)

theorem bern {a b d : ℤ} {x z : ℝ} {n : ℕ} (p : ι → B) (hl : ∀ i, (p i).length = n)
    (hab : a < b) (hd : 0 < d) (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d))
    (h : ∀ j < n+1, 0 < B₀.run (fun i => ueval ((Bivar.bern a b d (p i)).getD j []) z)) :
    0 < B₀.run (fun i => eval (p i) x z) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨y,s,hy,hs,he,hef⟩ := positive_points hab hd hx
  have hp := B₀.positive (fun c => ueval c z) [] y s hy hs he
    (fun i => Bivar.bern a b d (p i)) (fun i => by rw [length_bern,hl]) h
  simp only [folded_hom,hom_bern _ _ _ _ _ _ _ he hd',hef,hl,B₀.scaling] at hp
  exact pos_of_mul_pos_right hp (pow_pos hd' n).le

theorem fast {a b d : ℤ} {x : ℝ} {n : ℕ} (p : ι → U) (hl : ∀ i, (p i).length = n)
    (hab : a < b) (hd : 0 < d) (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d))
    (h : ∀ j < n+1, 0 < B₀.run (fun i => (((fastAux a b d (p i)).1.getD j 0:ℤ):ℝ))) :
    0 < B₀.run (fun i => ueval (p i) x) := by
  have hf (j : ℕ) (hj : j < n+1) :
      0 < B₀.run (fun i => ueval ((Bivar.bern a b d (liftX (p i))).getD j []) 0) := by
    have he (i : ι) : (fastAux a b d (p i)).1.getD j 0 =
        ((Bivar.bern a b d (liftX (p i))).getD j []).headD 0 := by
      rw [fastAux_eq,project]
      exact List.getD_map _ [] (fun c : U => c.headD 0)
    simpa only [ueval_zero,he] using h j hj
  have h₁ := B₀.bern (fun i => liftX (p i)) (fun i => by simp [liftX,hl]) hab hd hx hf
  simpa only [eval_liftX] using h₁

theorem locate {β : Type} {F : α → List β} {G : List α → List β}
    (hG : ∀ c p, G (c::p) = F c ++ G p)
    (a : α) (b : β) (p : List α) {m : ℕ}
    (hF : ∀ c ∈ p, (F c).length=m) {j k : ℕ} (hj : j < p.length) (hk : k < m) :
    (G p).getD (m*j+k) b = (F (p.getD j a)).getD k b := by
  induction p generalizing j with
  | nil => simp at hj
  | cons c p ih =>
    have hc := hF c (by simp)
    rw [hG]
    cases j with
    | zero =>
      rw [mul_zero,zero_add,List.getD_append _ _ _ _ (hk.trans_eq hc.symm),List.getD_cons_zero]
    | succ j =>
      rw [List.getD_cons_succ,mul_add _ j 1,mul_one]
      rw [List.getD_append_right _ _ _ _ (by omega),hc,show m*j + m + k - m = m*j+k by omega]
      exact ih (fun c hc => hF c (by simp [hc])) (by simpa using hj)

theorem inside {p : List α} {j : ℕ} (a : α) (h : j < p.length) : p.getD j a ∈ p := by
  rw [List.getD_eq_getElem p a h]
  exact List.getElem_mem h

theorem columns_pos {e f g : ℤ} {z : ℝ} {m n : ℕ} (p : ι → B) (hl : ∀ i, (p i).length=n)
    (hw : ∀ i, Fits m (p i))
    (hef : e < f) (hg : 0 < g) (hz : z ∈ Icc ((e:ℝ)/g) ((f:ℝ)/g))
    (h : ∀ k < (m+1)*n, 0 < B₀.run (fun i => (((columns e f g m (p i)).getD k 0:ℤ):ℝ))) :
    ∀ j < n, 0 < B₀.run (fun i => ueval ((p i).getD j []) z) := by
  intro j hj
  have hy (i) := hw i _ (inside [] (hj.trans_eq (hl i).symm))
  have h₁ (k) (hk : k < m+1) :=
    h ((m+1)*j+k) (lt_of_lt_of_le (show (m+1)*j+k < (m+1)*(j+1) by
      rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left _ hj))
  have h₂ (k) (hk : k < m+1) (i : ι) :
      (columns e f g m (p i)).getD ((m+1)*j+k) 0 =
        (fastAux e f g (pad m ((p i).getD j []))).1.getD k 0 :=
    locate (F:=fun c => (fastAux e f g (pad m c)).1) (G:=columns e f g m)
      (fun c p => by rw [columns]) [] 0 (p i)
      (fun c hc => length_col e f g (hw i c hc)) (hj.trans_eq (hl i).symm) hk
  have hp := B₀.fast (n:=m) (fun i => pad m ((p i).getD j [])) (by
    intro i; have := hy i
    simp only [pad,List.length_append,List.length_replicate]; omega) hef hg hz
    (fun k hk => by simpa only [h₂ k hk] using h₁ k hk)
  simpa only [eval_pad] using hp

theorem block_pos {C : Trivariate.Box} (hC : C.Valid) {u x z : ℝ} {m n : ℕ}
    (hx : C.Holds u x z) (p : ι → B) (hp : ∀ i, Trivariate.Box.shape n m (p i))
    (h : ∀ k < (m+2)*(n+2), 0 < B₀.run (fun i => (((C.block n m (p i)).getD k 0:ℤ):ℝ))) :
    0 < B₀.run (fun i => eval (p i) u x) := by
  obtain ⟨ha,hab,hb,he,hef,hf,_⟩ := hC
  have h₁ := B₀.bern (n:=n+1) (z:=x) (fun i => padB (n+1) (p i))
    (fun i => Trivariate.Box.padding (hp i)) hab (show 0 < C.d by omega) hx.1
    (B₀.columns_pos (n:=n+2) (m:=m+1) _
      (fun i => by rw [length_bern,Trivariate.Box.padding (hp i)])
      (fun i => ((hp i).2.padB _).bern (by omega) _ _ _) hef (by omega) hx.2.1 h)
  simpa only [eval_padB] using h₁

theorem flat_pos {C : Trivariate.Box} (hC : C.Valid) {u x z : ℝ} {m n l : ℕ}
    (hx : C.Holds u x z) (p : ι → T) (hp : ∀ i, Fits2 n m (p i))
    (hl : ∀ i, (p i).length=l)
    (h : ∀ k < (m+2)*(n+2)*l, 0 < B₀.run (fun i => (((C.flat n m (p i)).getD k 0:ℤ):ℝ))) :
    ∀ j < l, 0 < B₀.run (fun i => eval ((p i).getD j []) u x) := by
  intro j hj
  have h₁ (i : ι) : Trivariate.Box.shape n m ((p i).getD j []) :=
    hp i _ (inside [] (hj.trans_eq (hl i).symm))
  apply B₀.block_pos hC hx _ h₁
  intro k hk
  have h₂ (i : ι) :
      (C.flat n m (p i)).getD ((m+2)*(n+2)*j+k) 0 =
        (C.block n m ((p i).getD j [])).getD k 0 :=
    locate (F:=C.block n m) (G:=C.flat n m) (fun c p => by rw [Trivariate.Box.flat])
      [] 0 (p i) (fun c hc => C.block_length (hp i c hc)) (hj.trans_eq (hl i).symm) hk
  simp only [← h₂]
  apply h
  exact lt_of_lt_of_le (show _ < (m+2)*(n+2)*(j+1) by rw [Nat.mul_succ _ j]; omega)
    (Nat.mul_le_mul_left _ hj)

open Trivariate.Box

theorem whole_pos {C : Trivariate.Box} (hC : C.Valid) {u x z : ℝ} {m n k : ℕ}
    (hx : C.Holds u x z) (p : ι → T) (hp : ∀ i, Fits2 n m (p i))
    (hl : ∀ i, (p i).length ≤ k+1)
    (h : ∀ j < (m+2)*(n+2)*(k+2),
      0 < B₀.run (fun i => (((C.whole n m k (p i)).getD j 0:ℤ):ℝ))) :
    0 < B₀.run (fun i => value (p i) u x z) := by
  have hf := B₀.flat_pos hC hx (fun i => transform3 C.h C.i C.j (padT k (p i)))
    (fun i => (fits_padT (hp i) k).transformed _ _ _)
    (l:=k+2) (fun i => by rw [length_transform3,length_padT (hl i)]) h
  obtain ⟨_,_,_,_,_,_,hh,hhi,hi⟩ := hC
  have hj : 0 < C.j := by omega
  have hj' : 0 < (C.j:ℝ) := by exact_mod_cast hj
  obtain ⟨y,s,hy,hs,he,hef⟩ := positive_points hhi hj hx.2.2
  have ht := B₀.positive (fun c => eval c u x) [] y s hy hs he (n:=k+1)
    (fun i => transform3 C.h C.i C.j (padT k (p i)))
    (fun i => by rw [length_transform3,length_padT (hl i)]) hf
  simp only [folded_hv,hv_transform3 _ _ _ _ _ _ _ _ he hj',hef,length_padT (hl _),
    value_padT,B₀.scaling] at ht
  exact pos_of_mul_pos_right ht (pow_pos hj' (k+1)).le

end Blend
end Spencer.Empirical.Surface
