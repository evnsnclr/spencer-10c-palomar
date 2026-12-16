module

public import Spencer.Global.BivarBox

@[expose] public section

/-!
# Row widths of the homogeneous transform

Exact equality of packed integer rows recovers the original lists once
their widths are known, including every trailing zero.
-/
namespace Spencer.Global.Bivar.Packed

def width : B → ℕ
  | [] => 0
  | c :: p => max (max c.length 1) (width p)

def Sized (n : ℕ) (p : B) : Prop := ∀ c ∈ p, c.length = n

theorem size_uadd (p q : U) : (uadd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [uadd]
  | cons a p ih =>
    cases q with
    | nil => simp [uadd]
    | cons b q => simp only [uadd,List.length_cons,ih]; omega

theorem size_add {n m : ℕ} {p q : B}
    (h : p.length = q.length) (hp : Sized n p) (hq : Sized m q) :
    Sized (max n m) (add p q) := by
  induction p generalizing q with
  | nil => cases q <;> simp [Sized,add] at *
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [Sized,List.forall_mem_cons] at hp hq
      rw [add]
      exact List.forall_mem_cons.mpr ⟨by rw [size_uadd,hp.1,hq.1], ih h hp.2 hq.2⟩

theorem size_scale {n : ℕ} {p : B} (a : ℤ) (hp : Sized n p) : Sized n (scale a p) := by
  intro c hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
  simpa [uscale] using hp u hu

theorem size_pad {n : ℕ} {p q : B}
    (h : p.length + 1 = q.length) (hp : Sized n p) (hq : Sized n q) :
    Sized n (add (p ++ [[]]) q) := by
  induction p generalizing q with
  | nil =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h.symm
    simpa [Sized,add,uadd] using hq
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [Sized,List.forall_mem_cons] at hp hq
      rw [List.cons_append,add]
      exact List.forall_mem_cons.mpr ⟨by simp [size_uadd,hp.1,hq.1], ih h hp.2 hq.2⟩

theorem size_lin {n : ℕ} {p : B} (a b : ℤ) (hp : Sized n p) (hne : 0 < p.length) :
    Sized n (lin a b p) := by
  cases p with
  | nil => simp at hne
  | cons c p =>
    have hh : Sized n p := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [lin,scale,List.map_append]
    change Sized n (uadd (uscale a c) [] :: add ((scale a p) ++ [[]]) (scale b (c :: p)))
    refine List.forall_mem_cons.mpr ⟨?_,size_pad (by simp [scale]) (size_scale a hh) (size_scale b hp)⟩
    simp [size_uadd,uscale,hp c (by simp)]

theorem size_denpow (d : ℤ) (n : ℕ) : Sized 1 (denpow d n) := by
  induction n with
  | zero => simp [Sized,denpow]
  | succ n ih => exact size_lin _ _ ih (by simp [length_denpow])

theorem size_times {p : B} (c : U) (hp : Sized 1 p) :
    Sized (max c.length 1) (times p c) := by
  intro u hu
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hp w hw)
  simp [umul,size_uadd,uscale]

theorem size_bern (a b d : ℤ) (p : B) : Sized (width p) (bern a b d p) := by
  induction p with
  | nil => simp [Sized,width,bern]
  | cons c p ih =>
    rw [bern,width]
    exact size_add (by simp [times,length_denpow,length_lin,length_bern])
      (size_times c (size_denpow _ _)) (size_lin _ _ ih (by simp [length_bern]))

end Spencer.Global.Bivar.Packed
