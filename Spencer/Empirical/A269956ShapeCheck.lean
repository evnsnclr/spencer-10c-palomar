module

public import Spencer.Empirical.A269956ShiftData
public import Spencer.Global.BivarPriceModel

@[expose] public section

/-! # Rational rectangles for the shape and resource-shift derivatives -/

namespace Spencer.Empirical.A269956.Geometry
open Set Spencer.Global.Bivar Spencer.Global.Bivar.Price

def pLp : Form := Form.input (zzero (dx Lnum)) 24040685030000 (by decide)
def pHz : Form := Form.input (dz hnum) 100000000000000 (by decide)
def pH1 : Form := Form.input (zones hnum) 100000000000000 (by decide)
def pFixed := Form.scalar 1000 * pH1 - Form.scalar 705
def pSigma : Form := Form.input (zzero (dx σnum)) 24040685030000 (by decide)
def pSlow := Form.scalar 18 - pSigma

/-- A partition in progress with a separate row partition on each piece. -/
def scan (p : Form) (b : ℤ) (last : List ℤ) : List (ℤ × List ℤ) → ℤ → Bool
  | [], a => band ⟨a,b⟩ p 10000 last 0
  | (j,zs)::js, a => band ⟨a,j⟩ p 10000 zs 0 && scan p b last js j

theorem scan_pos {p : Form} {a b : ℤ} {last : List ℤ} {us : List (ℤ × List ℤ)}
    (hc : scan p b last us a = true)
    {u z : ℝ} (hu : u ∈ Icc (cut a) (cut b)) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < p.val u z := by
  have hz' : z ∈ Icc (cut 0) (cut 10000) := by simpa using hz
  induction us generalizing a with
  | nil =>
    rw [scan] at hc
    exact band_pos hc hu hz'
  | cons js us ih =>
    obtain ⟨j,zs⟩ := js
    rw [scan,Bool.and_eq_true] at hc
    rcases le_total u (cut j) with h|h
    · exact band_pos hc.1 ⟨hu.1,h⟩ hz'
    · exact ih hc.2 ⟨h,hu.2⟩

set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

theorem check_Lp : scan (-pLp) 10000 [] [(5000, [])] 0 = true := by
  decide +kernel

theorem check_Hz : scan pHz 10000 [] [(5000, [5000])] 0 = true := by
  decide +kernel

theorem check_Fixed : scan pFixed 10000 [] [(5000, [])] 0 = true := by
  decide +kernel

theorem check_Sigma : scan pSigma 10000 [] [(5000, [])] 0 = true := by
  decide +kernel

theorem check_Slow : scan pSlow 10000 [] [(5000, [])] 0 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Geometry
