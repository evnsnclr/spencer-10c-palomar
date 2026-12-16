module

public import Spencer.Empirical.TrivariatePoly

@[expose] public section

/-! # Homogeneous transform on the additional coordinate -/
namespace Spencer.Empirical.Trivariate
open Spencer.Global Spencer.Global.Bivar Spencer.Global.Bivar.Packed

def line (a b : ℤ) (p : T) : T :=
  plus (times a (p ++ [[]])) ([] :: times b p)
def scaledRows (q : B) (c : B) : T := q.map (fun r => scale (r.headD 0) c)
def transform3 (a b d : ℤ) : T → T
  | [] => [[]]
  | c :: p => plus (scaledRows (denpow d (p.length+1)) c) (line a b (transform3 a b d p))

noncomputable def hv : T → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | c::p, x, y, u, z => eval c u z * y^p.length + x*hv p x y u z

theorem length_times (a : ℤ) (p : T) : (times a p).length = p.length := by simp [times]
theorem length_line (a b : ℤ) (p : T) : (line a b p).length = p.length+1 := by
  simp [line,len_plus,length_times]

theorem length_transform3 (a b d : ℤ) (p : T) :
    (transform3 a b d p).length = p.length+1 := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [transform3,len_plus,length_line,scaledRows,length_denpow,ih]

theorem hv_plus (p q : T) (h : p.length=q.length) (x y u z : ℝ) :
    hv (plus p q) x y u z = hv p x y u z + hv q x y u z := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [plus,hv]
  | cons c p ih =>
    cases q with
    | nil => simp at h
    | cons e q =>
      have he : p.length = q.length := by simpa using h
      rw [plus,hv,hv,hv,eval_add,len_plus,ih _ he,he,max_self]
      ring

theorem hv_times (a : ℤ) (p : T) (x y u z : ℝ) :
    hv (times a p) x y u z = a*hv p x y u z := by
  induction p with
  | nil => simp [times,hv]
  | cons c p ih =>
    change hv (scale a c :: times a p) _ _ _ _ = _
    rw [hv,hv,eval_scale,length_times,ih]
    ring

theorem hv_append (p : T) (x y u z : ℝ) :
    hv (p++[[]]) x y u z = y * hv p x y u z := by
  induction p with
  | nil => simp [hv,eval]
  | cons c p ih =>
    rw [List.cons_append,hv,hv,ih,List.length_append]
    simp only [List.length_nil,List.length_cons,pow_succ]
    ring

theorem hv_line (a b : ℤ) (p : T) (x y u z : ℝ) :
    hv (line a b p) x y u z = (a*y+b*x)*hv p x y u z := by
  rw [line,hv_plus _ _ (by simp [length_times]),hv_times,hv_append,hv,hv_times,eval]
  ring

theorem hv_scaledRows (p c : B) (x y u z : ℝ) :
    hv (scaledRows p c) x y u z = Bivar.hom p x y 0 * eval c u z := by
  induction p with
  | nil => simp [scaledRows,hv,Bivar.hom]
  | cons b p ih =>
    change hv (scale (b.headD 0) c :: scaledRows p c) _ _ _ _ = _
    rw [hv,eval_scale,ih,Bivar.hom,ueval_zero]
    simp only [scaledRows,List.length_map]
    ring

theorem hv_transform3 (a b d : ℤ) (p : T) (x y u z : ℝ) (hxy : x+y=1)
    (hd : 0 < (d:ℝ)) :
    hv (transform3 a b d p) x y u z =
      (d:ℝ)^p.length*value p u z ((a*y+b*x)/d) := by
  induction p with
  | nil => simp [transform3,hv,value,eval]
  | cons c p ih =>
    rw [transform3,hv_plus _ _ (by simp [scaledRows,length_line,length_transform3,length_denpow]),
      hv_scaledRows,hom_denpow _ _ _ _ _ hxy,hv_line,ih,List.length_cons,value,pow_succ]
    field_simp

theorem Fits2.line {n m : ℕ} {p : T} (h : Fits2 n m p) (a b : ℤ) :
    Fits2 n m (line a b p) := by
  apply Fits2.plus
  · apply Fits2.times
    intro c hc
    rcases List.mem_append.mp hc with h1|h1
    · exact h c h1
    · simp only [List.mem_singleton] at h1
      subst c; simp [Fits]
  · intro c hc
    rcases List.mem_cons.mp hc with h1|h1
    · subst c; simp [Fits]
    · exact h.times b _ h1

theorem Fits2.transformed {n m : ℕ} {p : T} (h : Fits2 n m p) (a b d : ℤ) :
    Fits2 n m (transform3 a b d p) := by
  induction p with
  | nil => simp [transform3,Fits2,Fits]
  | cons c p ih =>
    rw [transform3]
    apply Fits2.plus
    · intro z hz
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      have h1 := h c (by simp)
      exact ⟨by rw [length_scale]; exact h1.1,h1.2.scale _⟩
    · exact (ih (fun z hz => h z (by simp [hz]))).line _ _

theorem mass_append (p : T) : mass (p ++ [[]]) = mass p := by
  induction p <;> simp [mass,total, *]

theorem mass_line (a b : ℤ) (p : T) : mass (line a b p) ≤ (|a| + |b|)*mass p := by
  refine (mass_plus _ _).trans ?_
  rw [mass,mass_times,mass_times,mass_append]
  simp [total,add_mul]

theorem mass_scaledRows {p : B} (hp : Sized 1 p) (c : B) :
    mass (scaledRows p c) = total c * total p := by
  induction p with
  | nil => simp [scaledRows,total,mass]
  | cons t p ih =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hp t (by simp))
    change total (scale a c) + mass (scaledRows p c) = _
    rw [total_scale,ih (fun x hx => hp x (by simp [hx])),total]
    simp [norm,mul_add,mul_comm]

theorem estimate_three (a b d : ℤ) (p : T) :
    mass (transform3 a b d p) ≤ (estimate a b d (p.map total)).1 ∧
    total (denpow d p.length) ≤ (estimate a b d (p.map total)).2 := by
  induction p with
  | nil => simp [transform3,total,norm,mass,estimate,denpow]
  | cons c p ih =>
    have hw := (total_lin d d (denpow d p.length)).trans
      (mul_le_mul_of_nonneg_left ih.2 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    simp only [List.map_cons,List.length_cons,estimate,abs_of_nonneg (total_nonneg c)]
    refine ⟨(mass_plus _ _).trans (add_le_add ?_ ?_),hw⟩
    · rw [mass_scaledRows (size_denpow _ _)]
      exact mul_le_mul_of_nonneg_left hw (total_nonneg c)
    · exact (mass_line a b _).trans
        (mul_le_mul_of_nonneg_left ih.1 (add_nonneg (abs_nonneg _) (abs_nonneg _)))

end Spencer.Empirical.Trivariate
