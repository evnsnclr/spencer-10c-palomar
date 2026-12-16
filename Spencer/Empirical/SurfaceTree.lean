module

public import Spencer.Empirical.SurfaceMix

@[expose] public section

/-! # Simultaneous subdivision of arbitrarily many packed streams -/
namespace Spencer.Empirical.Surface
open Set Spencer.Global.Bivar Spencer.Global.Bivar.Packed Spencer.Empirical.Trivariate

variable {ι : Type}

def scan (w : ℕ) (test : (ι → ℕ) → Bool) : ℕ → ℕ → (ι → ℕ) → Bool
  | 0, _, _ => false
  | h+1, n, p =>
    if n ≤ 1 then test p
    else
      let k := n/2
      let s := (w+1)*k
      let m := 2^s - 1
      scan w test h k (fun i => p i &&& m) && scan w test h (n-k) (fun i => p i >>> s)

theorem inside_take {m n : ℕ} {p : U} (hn : n ≤ p.length) (hm : m < n) :
    (p.take n).getD m 0 = p.getD m 0 := by
  have hl : (p.take n).length = n := by simp [min_eq_left hn]
  simpa only [List.take_append_drop] using
    (List.getD_append (p.take n) (p.drop n) 0 m (hm.trans_eq hl.symm)).symm

theorem inside_drop {m n : ℕ} {p : U} (hn : n ≤ p.length) (hm : n ≤ m) :
    (p.drop n).getD (m-n) 0 = p.getD m 0 := by
  have hl : (p.take n).length = n := by simp [min_eq_left hn]
  simpa only [List.take_append_drop,hl] using
    (List.getD_append_right (p.take n) (p.drop n) 0 m (hl.trans_le hm)).symm

theorem scan_sound {w : ℕ} (B₀ : Blend ι) {test : (ι → ℕ) → Bool}
    (hgood : ∀ x, test x = true → 0 < B₀.run (fun i => (unpack w (x i):ℝ)))
    (d : ℕ) {n : ℕ} (p : ι → U) (hb : ∀ i, Bounded w (p i)) (hl : ∀ i, (p i).length=n)
    (h : scan w test d n (fun i => (bias w (p i)).toNat) = true) :
    ∀ j < n, 0 < B₀.run (fun i => (((p i).getD j 0:ℤ):ℝ)) := by
  induction d generalizing p n with
  | zero => simp [scan] at h
  | succ d ih =>
    rw [scan] at h
    intro j hj
    split at h
    next hn =>
      have h₀ : j = 0 := by omega
      have he (i : ι) : unpack w (bias w (p i)).toNat = (p i).getD j 0 := by
        obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp ((hl i).trans (by omega))
        have hb' := hb i
        rw [ha] at hb'
        rw [ha,h₀,List.getD_cons_zero,unpack_one hb']
      simpa only [he] using hgood _ h

    next hn =>
      let k := n/2
      have hk : k ≤ n := Nat.div_le_self _ _
      have hs (i : ι) := divide_bias (hb i) (hk.trans_eq (hl i).symm)
      simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at h
      simp only [pow_mul,Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := h
      by_cases hj' : j < k
      · have hs₁ := ih (n:=k) (fun i => (p i).take k) (fun i => ((hb i).split k).1)
          (fun i => by simp [hl,min_eq_left hk])
          (by simpa only [← fun i => (hs i).1] using h₁) j hj'
        simpa only [fun i => inside_take (hk.trans_eq (hl i).symm) hj'] using hs₁
      · have hs₂ := ih (n:=n-k) (fun i => (p i).drop k) (fun i => ((hb i).split k).2)
          (fun i => by simp [hl])
          (by simpa only [← fun i => (hs i).2] using h₂) (j-k) (by omega)
        simpa only [fun i => inside_drop (hk.trans_eq (hl i).symm) (le_of_not_gt hj')] using hs₂

theorem positive {bits n m k d : ℕ} {C : Trivariate.Box} (hC : C.Valid)
    (B₀ : Blend ι) {test : (ι → ℕ) → Bool}
    (hgood : ∀ x, test x = true → 0 < B₀.run (fun i => (unpack bits (x i):ℝ)))
    (p : ι → Code) (hb : ∀ i, (p i).testBound bits n m k C = true)
    (h : scan bits test d ((m+2)*(n+2)*(k+2)) (fun i => (p i).packed bits n m k C) = true)
    {u x z : ℝ} (hx : C.Holds u x z) :
    0 < B₀.run (fun i => value (p i).poly u x z) := by
  have hp (i : ι) := Code.packed_eq hC (hb i)
  apply B₀.whole_pos hC hx _ (fun i => (hp i).1.fits) (fun i => (hp i).1.height)
  apply scan_sound B₀ hgood d _ (fun i => (hp i).2.1) (fun i => (hp i).2.2.1)
  simpa only [fun i => (hp i).2.2.2] using h

end Spencer.Empirical.Surface
