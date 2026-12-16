module

public import Spencer.Global.BivarDirect

@[expose] public section

/-! # Trivariate integer polynomials and degree estimates

The outer coefficient list is in the row interpolation parameter. Each
coefficient is a polynomial in progress and the cutoff location. -/
namespace Spencer.Empirical.Trivariate
open Spencer.Global.Bivar Spencer.Global.Bivar.Packed

abbrev T := List B

noncomputable def value : T → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | c::p, u, x, z => eval c u x + z * value p u x z

def mass : T → ℤ
  | [] => 0
  | c::p => total c + mass p

def plus : T → T → T
  | [], q => q
  | p, [] => p
  | a::p, b::q => add a b :: plus p q

def times (a : ℤ) (p : T) := p.map (scale a)
def rowTimes (a : B) (p : T) := p.map (mul a)

def product : T → T → T
  | [], _ => []
  | a :: p, q => plus (rowTimes a q) ([] :: product p q)

theorem value_plus (p q : T) (u x z : ℝ) :
    value (plus p q) u x z = value p u x z + value q u x z := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih =>
    cases q <;> simp [plus,value,eval_add,ih]
    ring

theorem value_times (a : ℤ) (p : T) (u x z : ℝ) :
    value (times a p) u x z = a * value p u x z := by
  induction p with
  | nil => simp [times,value]
  | cons c p ih =>
    change value (scale a c :: times a p) _ _ _ = _
    rw [value,eval_scale,ih,value]
    ring

theorem value_rowTimes (a : B) (p : T) (u x z : ℝ) :
    value (rowTimes a p) u x z = eval a u x * value p u x z := by
  induction p with
  | nil => simp [rowTimes,value]
  | cons c p ih =>
    change value (mul a c :: rowTimes a p) _ _ _ = _
    rw [value,eval_mul,ih,value]
    ring

theorem value_product (p q : T) (u x z : ℝ) :
    value (product p q) u x z = value p u x z * value q u x z := by
  induction p with
  | nil => simp [product,value]
  | cons a p ih =>
    rw [product,value_plus,value_rowTimes,value,eval,ih,value]
    ring

theorem mass_nonneg (p : T) : 0 ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (total_nonneg a) ih

theorem mass_plus (p q : T) : mass (plus p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [mass,plus]
  | cons c p ih =>
    cases q with
    | nil => simp [mass,plus]
    | cons d q =>
      rw [plus,mass,mass,mass]
      linarith only [total_add c d,ih q]

theorem mass_times (a : ℤ) (p : T) : mass (times a p) = |a| * mass p := by
  induction p with
  | nil => simp [mass,times]
  | cons c p ih =>
    change total (scale a c) + mass (times a p) = _
    rw [mass,total_scale,ih,mul_add]

theorem mass_row (a : B) (q : T) : mass (rowTimes a q) ≤ total a * mass q := by
  induction q with
  | nil => simp [rowTimes,mass]
  | cons c q ih =>
    change total (mul a c) + mass (rowTimes a q) ≤ _
    rw [mass,mul_add]
    exact add_le_add (total_mul _ _) ih

theorem mass_product (p q : T) : mass (product p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [product,mass]
  | cons c p ih =>
    rw [product,mass,add_mul]
    refine (mass_plus _ _).trans (add_le_add (mass_row _ _) ?_)
    simpa [mass,total] using ih

theorem len_umul (p q : U) {k : ℕ} (h : q.length ≤ k+1) :
    (umul p q).length ≤ p.length+k := by
  induction p with
  | nil => simp [umul]
  | cons a p ih =>
    simp only [umul,size_uadd,uscale,List.length_map,List.length_cons]
    omega

theorem len_mul (p q : B) {k : ℕ} (h : q.length ≤ k+1) :
    (mul p q).length ≤ p.length+k := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul,height_add,byRow,List.length_map,List.length_cons]
    omega

theorem fits_mul {p q : B} {n m : ℕ} (hp : Fits (n+1) p) (hq : Fits (m+1) q) :
    Fits (n+m+1) (mul p q) := by
  induction p with
  | nil => simp [mul,Fits]
  | cons a p ih =>
    rw [mul]
    apply Fits.add
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      have := len_umul a b (hq b hb)
      have := hp a (by simp)
      omega
    · intro c hc
      rcases List.mem_cons.mp hc with h|h
      · subst c; simp
      · exact ih (fun x hx => hp x (by simp [hx])) c h

theorem len_plus (p q : T) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus]
    | cons b q => simp only [plus,List.length_cons,ih]; omega

theorem len_product (p q : T) {k : ℕ} (h : q.length ≤ k+1) :
    (product p q).length ≤ p.length+k := by
  induction p with
  | nil => simp [product]
  | cons a p ih =>
    simp only [product,len_plus,rowTimes,List.length_map,List.length_cons]
    omega

def Fits2 (n m : ℕ) (p : T) := ∀ c ∈ p, c.length ≤ n+1 ∧ Fits (m+1) c

theorem Fits2.times {p : T} {n m : ℕ} (hp : Fits2 n m p) (a : ℤ) :
    Fits2 n m (times a p) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact ⟨by simpa [scale] using (hp b hb).1,(hp b hb).2.scale _⟩

theorem Fits2.mono {p : T} {n m n' m' : ℕ} (hp : Fits2 n m p)
    (hn : n ≤ n') (hm : m ≤ m') : Fits2 n' m' p := by
  intro c hc
  exact ⟨(hp c hc).1.trans (Nat.succ_le_succ hn),(hp c hc).2.mono (Nat.succ_le_succ hm)⟩

theorem Fits2.plus {p q : T} {n m : ℕ} (hp : Fits2 n m p) (hq : Fits2 n m q) :
    Fits2 n m (plus p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      intro c hc
      rw [Trivariate.plus] at hc
      rcases List.mem_cons.mp hc with h|h
      · subst c
        obtain ⟨h1,h2⟩ := hp a (by simp)
        obtain ⟨h3,h4⟩ := hq b (by simp)
        exact ⟨by rw [height_add]; exact max_le h1 h3,h2.add h4⟩
      · exact ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) c h

theorem Fits2.product {p q : T} {n m n' m' : ℕ} (hp : Fits2 n m p) (hq : Fits2 n' m' q) :
    Fits2 (n+n') (m+m') (product p q) := by
  induction p with
  | nil => simp [Trivariate.product,Fits2]
  | cons a p ih =>
    rw [Trivariate.product]
    apply Fits2.plus
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      obtain ⟨ha,hpa⟩ := hp a (by simp)
      obtain ⟨hb,hqb⟩ := hq b hb
      exact ⟨by have := len_mul a b hb; omega,fits_mul hpa hqb⟩
    · intro c hc
      rcases List.mem_cons.mp hc with h|h
      · subst c; simp [Fits]
      · exact ih (fun x hx => hp x (by simp [hx])) c h

end Spencer.Empirical.Trivariate
