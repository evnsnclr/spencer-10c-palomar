module

public import Spencer.Legendre.A2698642Start
public import Spencer.Legendre.P15Data
public import Spencer.Global.BivarFast
public import Spencer.Global.BivarTaylor

@[expose] public section

/-! # Exact transition certificates

Substitute z=lo*x²/L(lo) in the time-zero slice of h and
substitute (T±x−a)/(b−a) in the polynomial p. The two difference
polynomials share one strictly positive scaling factor. Their domains
meet at b−T, where the increasing argument reaches the join of the
polynomial with the exponential continuation. -/
namespace Spencer.Legendre.A2698642
open Spencer.Empirical.A269956 (coord D L h hnum lo eval_xzero start_eq)
open Spencer.Global.Bivar
open Spencer.Legendre.P15 (a b pc PD pDen)

def switchH : U := compose [0,0,2729657485000] 44397956326963 (hnum.headD [])
def switchHD : ℤ := 100000000000000 * 44397956326963^13
def switchP (s : ℤ) : U := compose [834845232909,200000000000*s] 847000000000 P15.pnum
def switchPD : ℤ := pDen * 847000000000^32
def switchTop : U := uadd [240347219958028673 * switchHD] (uscale 5454912453910000000000 switchH)
def switchScale : ℤ := 5459314970000000000000 * switchHD
def switchDelta (q : U) : U :=
  usub (uscale switchPD switchTop) (uscale switchScale (uadd (switchP (-1)) q))

def joinValue : U := [54038388350 * 847000000000^32]

set_option Elab.async false

set_option maxHeartbeats 16000000 in
theorem switch_check_1 : ucheck 0 12154767091 200000000000 (switchDelta (switchP 1)) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_2 : ucheck 1215476709100 21076569973819 20000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_3 : ucheck 42153139947638 62014233212357 40000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_4 : ucheck 124028466424714 143889559689433 80000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_5 : ucheck 287779119378866 307640212643585 160000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_6 : ucheck 307640212643585 327501305908304 160000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_7 : ucheck 163750652954152 183611746218871 80000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_8 : ucheck 183611746218871 203472839483590 80000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_9 : ucheck 101736419741795 121597513006514 40000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_10 : ucheck 121597513006514 141458606271233 40000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_11 : ucheck 565834425084932 585695518349651 160000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_12 : ucheck 585695518349651 605556611614370 160000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem switch_check_13 : ucheck 302778305807185 322639399071904 80000000000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

end Spencer.Legendre.A2698642
