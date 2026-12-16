module

public import Spencer.Global.BivarDirectCircuit

@[expose] public section

/-! # Packing the full rectangular Bernstein table into one integer -/
namespace Spencer.Global.Bivar.Packed

theorem norm_map (p : B) : norm (p.map norm) = total p := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [norm,total,ih,abs_of_nonneg (norm_nonneg c)]

theorem total_padB (n : ℕ) (p : B) : total (padB n p) = total p := by
  suffices ∀ k, total (p ++ List.replicate k []) = total p by exact this _
  intro k
  induction p with
  | nil => induction k <;> simp_all [List.replicate_succ,total,norm]
  | cons c p ih => simp [total,ih]

theorem Fits.padB {p : B} {m : ℕ} (h : Fits m p) (n : ℕ) : Fits m (padB n p) := by
  intro c hc
  rcases List.mem_append.mp hc with h1|h1
  · exact h c h1
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h1
    simp

theorem Fits.bern {p : B} {m : ℕ} (h : Fits m p) (hm : 0 < m) (a b d : ℤ) :
    Fits m (bern a b d p) := by
  intro c hc
  rw [size_bern a b d p c hc]
  exact h.bound hm

theorem encode_cat (r : ℤ) (p q : U) :
    encode r (p++q) = encode r p + r^p.length * encode r q := by
  induction p with
  | nil => simp [encode]
  | cons c p ih =>
    rw [List.cons_append,encode,ih,encode,List.length_cons,pow_succ]
    ring

theorem norm_cat (p q : U) : norm (p++q) = norm p + norm q := by
  induction p with
  | nil => simp [norm]
  | cons c p ih => simp [norm,ih,add_assoc]

def columns (e f g : ℤ) (m : ℕ) : B → U
  | [] => []
  | c :: p => (fastAux e f g (pad m c)).1 ++ columns e f g m p

theorem length_col (e f g : ℤ) {m : ℕ} {c : U} (hc : c.length ≤ m) :
    (fastAux e f g (pad m c)).1.length = m + 1 := by
  have h : (pad m c).length = m := by
    simp only [pad,List.length_append,List.length_replicate]
    omega
  simp [fastAux_eq,project,length_bern,liftX,h]

theorem length_columns (e f g : ℤ) {m : ℕ} {p : B} (h : Fits m p) :
    (columns e f g m p).length = (m+1)*p.length := by
  induction p with
  | nil => simp [columns]
  | cons c p ih =>
    rw [columns,List.length_append,length_col _ _ _ (h c (by simp)),
      ih (fun q hq => h q (by simp [hq])),List.length_cons,mul_add,mul_one,add_comm]

theorem norm_columns (e f g : ℤ) (he : |e|+|f| ≤ |g|+|g|) {m : ℕ} {p : B}
    (h : Fits m p) : norm (columns e f g m p) ≤ total p * (|g|+|g|)^m := by
  induction p with
  | nil => simp [columns,norm,total]
  | cons c p ih =>
    rw [columns,norm_cat,total,add_mul]
    refine add_le_add ?_ (ih (fun q hq => h q (by simp [hq])))
    have h0 := h c (by simp)
    have hl : (pad m c).length = m := by
      simp only [pad,List.length_append,List.length_replicate]
      omega
    have ht := (estimate_le e f g (pad m c)).1.trans (estimate_bound _ _ _ _ he).1
    rwa [norm_pad,hl] at ht

theorem fastHom (a b d r : ℤ) (u : U) :
    encode r (fastAux a b d u).1 = hom (a+r*b) (d+r*d) u.length u :=
  congrArg Prod.fst ((transform_eq a b d r u).symm.trans (hom_transform a b d r u))

theorem encode_columns (e f g r : ℤ) {m : ℕ} {p : B} (h : Fits m p) :
    encode r (columns e f g m p) =
      encode (r^(m+1)) (image (e+r*f) (g+r*g) m p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have h0 := h c (by simp)
    have hl : (pad m c).length = m := by
      simp only [pad,List.length_append,List.length_replicate]
      omega
    rw [columns,encode_cat,length_col _ _ _ h0,fastHom,hl,hom_pad,
      ih (fun q hq => h q (by simp [hq]))]
    rfl

theorem columns_positive (e f g : ℤ) (m : ℕ) (p : B)
    (hc : (columns e f g m p).all (fun c => decide (0 < c)) = true) :
    ∀ c ∈ p, fast e f g (pad m c) = true := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [columns,List.all_append,Bool.and_eq_true] at hc
    intro c h
    rcases List.mem_cons.mp h with he|he
    · subst c; exact hc.1
    · exact ih hc.2 c he

end Spencer.Global.Bivar.Packed
