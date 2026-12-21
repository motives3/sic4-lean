import Sic4.AnchorOrbit
import Sic4.AntiAction

/-! Diagrams in the gauge of the first vertex. In this gauge the
two boundary arcs touching the first vertex equal one. This leaves
one signed boundary exponent. No auxiliary arc is cancelled. -/
noncomputable section
namespace Sic4.Anchor
open Finset Link

set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

theorem edge_cancel (S : SIC) {i j : Label} (ne : i ≠ j) :
    edge S i j * edge S j i = 1 := by
  have sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [edge, edge, mul_mul_mul_comm, ← pow_two, sq, Flow.digon, if_neg ne]
  norm_num

theorem edge_star (S : SIC) (i j : Label) : star (edge S i j) = edge S j i := by
  rw [edge, star_mul, Flow.reverse, Complex.star_def, Complex.conj_ofReal, mul_comm, edge]

/-- Row and column factors at the first vertex, with its own phase fixed. -/
def gauge (S : SIC) (a i : Label) : ℂ := if a = i then 1 else edge S a i

theorem gauge_unit (S : SIC) (a i : Label) :
    gauge S a i * star (gauge S a i) = 1 := by
  unfold gauge
  split
  · simp
  · rename_i h
    rw [edge_star, edge_cancel S h]

def bond (S : SIC) (a i j : Label) : ℂ :=
  gauge S a i * edge S i j * star (gauge S a j)

theorem bond_from (S : SIC) {a i : Label} (h : a ≠ i) :
    bond S a a i = 1 := by
  simp only [bond, gauge, if_true, if_neg h, one_mul, edge_star, edge_cancel S h]

theorem bond_to (S : SIC) {a i : Label} (h : a ≠ i) :
    bond S a i a = 1 := by
  simp only [bond, gauge, if_true, if_neg h, star_one, mul_one, edge_cancel S h]

theorem bond_off (S : SIC) {a i j : Label} (hi : a ≠ i) (hj : a ≠ j) :
    bond S a i j = phase S a i j := by
  rw [bond, gauge, gauge, if_neg hi, if_neg hj, edge_star, cycle]

theorem bond_cycle (S : SIC) (a i j k : Label) :
    bond S a i j * bond S a j k * bond S a k i = phase S i j k := by
  rw [← cycle]
  unfold bond
  calc
    _ = (edge S i j * edge S j k * edge S k i) *
        (gauge S a i * star (gauge S a i)) *
        (gauge S a j * star (gauge S a j)) *
        (gauge S a k * star (gauge S a k)) := by ring
    _ = _ := by rw [gauge_unit, gauge_unit, gauge_unit, mul_one, mul_one, mul_one]

def Triple.swap (p : Triple) : Triple := ⟨p.a,p.c,p.b,p.ac,p.ab,p.bc.symm⟩

def tau (S : SIC) (p : Triple) : ℂ := phase S p.a p.b p.c

theorem tau_unit (S : SIC) (p : Triple) : tau S p * star (tau S p) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, tau, phase_normSq S _ _ _ p.ab p.ac p.bc,
    Complex.ofReal_one]

theorem tau_ne (S : SIC) (p : Triple) : tau S p ≠ 0 :=
  left_ne_zero_of_mul_eq_one (tau_unit S p)

/-- A signed multiplicity selects a direction. A negative multiplicity
uses the reverse arc even when the auxiliary label equals an anchor. -/
def directed (S : SIC) (a i j : Label) (m : ℤ) : ℂ :=
  if 0 ≤ m then bond S a i j ^ m.natAbs else bond S a j i ^ m.natAbs

structure Spoke where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def Spoke.val (u : Spoke) (S : SIC) (p : Triple) (i : Label) : ℂ :=
  directed S p.a p.a i u.x * directed S p.a p.b i u.y * directed S p.a p.c i u.z

inductive Filling
  | empty
  | single (u : Spoke)
  | pair (u v : Spoke) (d : ℕ)
  deriving DecidableEq

def Filling.val (S : SIC) (p : Triple) : Filling → ℂ
  | .empty => 1
  | .single u => ∑ i, u.val S p i
  | .pair u v d => ∑ i, ∑ j, u.val S p i * v.val S p j * bond S p.a i j ^ d

structure Diagram where
  fill : Filling
  power : ℤ
  deriving DecidableEq

def Diagram.val (d : Diagram) (S : SIC) (p : Triple) : ℂ :=
  d.fill.val S p * tau S p ^ d.power

def Diagram.next (d : Diagram) : Diagram := ⟨d.fill, d.power + 1⟩

theorem Diagram.val_next (d : Diagram) (S : SIC) (p : Triple) :
    d.next.val S p = tau S p * d.val S p := by
  simp only [next, val, zpow_add₀ (tau_ne S p), zpow_one]
  ring

def Spoke.swap (u : Spoke) : Spoke := ⟨u.x,u.z,u.y⟩

def Filling.swap : Filling → Filling
  | .empty => .empty
  | .single u => .single u.swap
  | .pair u v n => .pair u.swap v.swap n

def Diagram.swap (d : Diagram) : Diagram := ⟨d.fill.swap, -d.power⟩

theorem Spoke.val_swap (u : Spoke) (S : SIC) (p : Triple) (i : Label) :
    u.swap.val S p i = u.val S p.swap i := by
  simp only [val,swap,Triple.swap]
  ring

theorem Diagram.val_swap (d : Diagram) (S : SIC) (p : Triple) :
    d.swap.val S p = d.val S p.swap := by
  have h : tau S p.swap = (tau S p)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (tau_unit S p), tau, tau, phase_reverse]
    rfl
  have he : d.fill.swap.val S p = d.fill.val S p.swap := by
    cases d.fill <;> simp only [Filling.swap, Filling.val, Spoke.val_swap, Triple.swap]
  rw [val, swap, he, zpow_neg, val, h, inv_zpow]

end Sic4.Anchor
