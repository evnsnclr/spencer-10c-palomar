module

public import Spencer.Global.BivarPackedMask

@[expose] public section

/-! # Extent and size bounds for homogeneous evaluation of a polynomial circuit -/
namespace Spencer.Global.Bivar.Packed

theorem norm_umul (p q : U) : norm (umul p q) ≤ norm p * norm q := by
  induction p with
  | nil => simp [umul,norm]
  | cons a p ih =>
    rw [umul,norm,add_mul]
    refine (norm_add _ _).trans (add_le_add (norm_scale _ _).le ?_)
    simpa [norm] using ih

theorem total_byRow (p : U) (q : B) : total (byRow p q) ≤ norm p * total q := by
  induction q with
  | nil => simp [byRow,total]
  | cons a q ih =>
    change norm (umul p a) + total (byRow p q) ≤ norm p * (norm a + total q)
    rw [mul_add]
    exact add_le_add (norm_umul _ _) ih

theorem total_mul (p q : B) : total (mul p q) ≤ total p * total q := by
  induction p with
  | nil => simp [mul,total]
  | cons c p ih =>
    rw [mul,total,add_mul]
    refine (total_add _ _).trans (add_le_add (total_byRow _ _) ?_)
    simpa [total,norm] using ih

theorem height_add (p q : B) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add,List.length_cons,ih]; omega

theorem height_mul (p q : B) : (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul,height_add,byRow,List.length_map,List.length_cons]
    omega

theorem height_umul (p q : U) : (umul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [umul]
  | cons a p ih =>
    simp only [umul,size_uadd,uscale,List.length_map,List.length_cons]
    omega

def Fits (m : ℕ) (p : B) := ∀ c ∈ p, c.length ≤ m

theorem fits_width (p : B) : Fits (width p) p := by
  induction p with
  | nil => simp [Fits]
  | cons a p ih =>
    intro c hc
    rcases List.mem_cons.mp hc with h|h
    · subst c; rw [width]; omega
    · specialize ih c h; rw [width]; omega

theorem Fits.mono {m n : ℕ} {p : B} (hp : Fits m p) (h : m ≤ n) : Fits n p :=
  fun c hc => (hp c hc).trans h

theorem Fits.bound {m : ℕ} {p : B} (hp : Fits m p) (hm : 0 < m) : width p ≤ m := by
  induction p with
  | nil => simp [width]
  | cons a p ih =>
    have h := hp a (by simp)
    specialize ih (fun c hc => hp c (by simp [hc]))
    rw [width]; omega

theorem Fits.scale {m : ℕ} {p : B} (hp : Fits m p) (a : ℤ) : Fits m (scale a p) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  simpa [uscale] using hp b hb

theorem Fits.add {m : ℕ} {p q : B} (hp : Fits m p) (hq : Fits m q) : Fits m (add p q) := by
  induction p generalizing q with
  | nil => simpa [Bivar.add] using hq
  | cons a p ih =>
    cases q with
    | nil => simpa [Bivar.add] using hp
    | cons b q =>
      intro c hc
      rw [Bivar.add] at hc
      rcases List.mem_cons.mp hc with h|h
      · subst c
        rw [size_uadd]
        exact max_le (hp a (by simp)) (hq b (by simp))
      · exact ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) c h

theorem Fits.mul {m n : ℕ} {p q : B} (hp : Fits m p) (hq : Fits n q) :
    Fits (m+n) (mul p q) := by
  induction p with
  | nil => simp [Fits,Bivar.mul]
  | cons a p ih =>
    rw [Bivar.mul]
    apply Fits.add
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      exact (height_umul a b).trans (Nat.add_le_add (hp a (by simp)) (hq b hb))
    · intro c hc
      rcases List.mem_cons.mp hc with h|h
      · subst c; simp
      · exact ih (fun x hx => hp x (by simp [hx])) c h

end Spencer.Global.Bivar.Packed
