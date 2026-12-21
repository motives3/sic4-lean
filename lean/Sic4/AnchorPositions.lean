import Sic4.AnchorCover
import Sic4.AnchorLive

/-! Locating the five weight diagrams in the dephased coordinates.
The auxiliary label in each sum may be any of the sixteen labels. -/
noncomputable section
namespace Sic4.Anchor
open Finset Link

def unitRow : Diagram := ⟨.empty,0⟩
def abRow : Diagram := ⟨.single ⟨-3,3,0⟩,0⟩
def baRow : Diagram := ⟨.single ⟨3,-3,0⟩,0⟩
def bcRow : Diagram := ⟨.single ⟨0,-3,3⟩,3⟩
def cbRow : Diagram := ⟨.single ⟨0,3,-3⟩,-3⟩

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

theorem unit_val (S : SIC) (p : Triple) : unitRow.val S p = 1 := by
  simp [unitRow,Diagram.val,Filling.val]

theorem ab_val (S : SIC) (p : Triple) : abRow.val S p = phi S p.a p.b := by
  simp only [abRow,Diagram.val,Filling.val,zpow_zero,mul_one,phi]
  refine sum_congr rfl fun i _ => ?_
  rw [← bond_cycle S p.a, bond_from S p.ab]
  norm_num [Spoke.val, directed]
  ring

theorem ba_val (S : SIC) (p : Triple) : baRow.val S p = phi S p.b p.a := by
  simp only [baRow,Diagram.val,Filling.val,zpow_zero,mul_one,phi]
  refine sum_congr rfl fun i _ => ?_
  rw [← bond_cycle S p.a, bond_to S p.ab]
  norm_num [Spoke.val, directed]
  ring

theorem bc_val (S : SIC) (p : Triple) : bcRow.val S p = phi S p.b p.c := by
  simp only [bcRow,Diagram.val,Filling.val,sum_mul,phi]
  refine sum_congr rfl fun i _ => ?_
  rw [← bond_cycle S p.a, bond_off S p.ab p.ac, show (3 : ℤ) = ↑(3 : ℕ) from rfl,
    zpow_natCast]
  norm_num [Spoke.val, directed, tau]
  ring

theorem cb_val (S : SIC) (p : Triple) : cbRow.val S p = phi S p.c p.b := by
  simp only [cbRow,Diagram.val,Filling.val,sum_mul,phi]
  refine sum_congr rfl fun i _ => ?_
  have hi : (tau S p)⁻¹ = phase S p.a p.c p.b := by
    rw [inv_eq_of_mul_eq_one_right (tau_unit S p),tau,phase_reverse]
  rw [← bond_cycle S p.a, bond_off S p.ac p.ab, ← hi, zpow_neg, ← inv_zpow,
    show (3 : ℤ) = ↑(3 : ℕ) from rfl, zpow_natCast]
  norm_num [Spoke.val, directed]
  ring

structure Positions {n : ℕ} (d : Rows n) (r : RowIds n) : Prop where
  one : d r.one = unitRow
  ab : d r.ab = abRow
  ba : d r.ba = baRow
  bc : d r.bc = bcRow
  cb : d r.cb = cbRow

theorem Positions.present {n : ℕ} {d : Rows n} {r : RowIds n} (h : Positions d r) (S : SIC) :
    HasRows S r (values d S) sample := by
  constructor <;> intro p <;> simp only [values, Matrix.of_apply]
  · rw [h.one, unit_val]
  · rw [h.ab, ab_val]
  · rw [h.ba, ba_val]
  · rw [h.bc, bc_val]
  · rw [h.cb, cb_val]

end Sic4.Anchor
