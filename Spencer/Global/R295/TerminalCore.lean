module

public import Spencer.Global.R295.TerminalShape
public import Spencer.Global.R295.RankCore
public import Spencer.Global.Core
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The two-sided margin barrier

The two one-sided costs are added. Positive resources permit
division by the square root, and the cutoff cost is exactly that sum.
-/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.R295.RankMargin
open Margin

variable (m : RankMargin)

def P (c v y : ℝ) : ℝ :=
  m.phi ((c - y) / √v) + m.phi ((c + y) / √v)

def OK (c v y : ℝ) : Prop :=
  m.a ≤ (c - y) / √v ∧ m.a ≤ (c + y) / √v ∧ m.P c v y ≤ 1

def F (c v y : ℝ) : ℝ := m.P c v y / v - 1

def D (c v y : ℝ) : ℝ :=
  (m.psi ((c - y) / √v) + m.psi ((c + y) / √v)) / (2 * v ^ 2)

def W (c v y : ℝ) : ℝ :=
  (m.ddphi ((c - y) / √v) + m.ddphi ((c + y) / √v)) / v ^ 2

variable {c lo hi v w y : ℝ}

theorem P_pos (h : m.OK c v y) : 0 < m.P c v y :=
  add_pos (m.phi_pos h.1) (m.phi_pos h.2.1)

theorem D_pos (hv : 0 < v) (h : m.OK c v y) : 0 < m.D c v y :=
  div_pos (add_pos (m.phi_psi_pos h.1) (m.phi_psi_pos h.2.1)) (by positivity)

theorem arg_down {r : ℝ} (hv : 0 < v) (hw : 0 < w) (hwv : w ≤ v)
    (h : m.a ≤ r / √v) : r / √v ≤ r / √w := by
  have hr : 0 < r := (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hv)).mp (m.a_pos.trans_le h)
  exact div_le_div_of_nonneg_left hr.le (Real.sqrt_pos.mpr hw) (Real.sqrt_le_sqrt hwv)

theorem down (hv : 0 < v) (hw : 0 < w) (hwv : w ≤ v) (h : m.OK c v y) :
    m.OK c w y := by
  have h₁ := m.arg_down hv hw hwv h.1
  have h₂ := m.arg_down hv hw hwv h.2.1
  refine ⟨h.1.trans h₁, h.2.1.trans h₂, le_trans ?_ h.2.2⟩
  exact add_le_add (m.phi_anti (mem_Ici.mpr h.1) (mem_Ici.mpr (h.1.trans h₁)) h₁)
    (m.phi_anti (mem_Ici.mpr h.2.1) (mem_Ici.mpr (h.2.1.trans h₂)) h₂)

theorem arg_strict (h : m.OK c v y) : m.a < (c - y) / √v ∧ m.a < (c + y) / √v := by
  have hl := m.phi_pos h.1
  have hr := m.phi_pos h.2.1
  have hs := h.2.2
  unfold P at hs
  constructor
  · refine h.1.lt_of_ne ?_
    intro e
    have hm := m.phi_start
    rw [e] at hm
    linarith
  · refine h.2.1.lt_of_ne ?_
    intro e
    have hm := m.phi_start
    rw [e] at hm
    linarith

end Spencer.Global.R295.RankMargin
