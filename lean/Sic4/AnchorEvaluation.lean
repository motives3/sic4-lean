import Sic4.AnchorDigits
import Sic4.AnchorReduce
import Sic4.AnchorRankPacked

/-! Reducing every diagram evaluation to the finite arithmetic checked
on the selected minors. No generic SIC is reduced modulo a prime. -/
namespace Sic4.Anchor.Finite
open Finset Link
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem chart_correct (i j : Label) :
    Reduces (bond standard 0 i j) (chart i j) := by
  rw [entries, bond]
  apply Reduces.mul
  · apply Reduces.mul
    · unfold gauge
      split
      · exact Reduces.one
      · exact reduces_edge _ _
    · exact reduces_edge _ _
  · unfold gauge
    split
    · rw [star_one]
      exact Reduces.one
    · rw [edge_star]
      exact reduces_edge _ _

theorem directed_correct (i j : Label) (m : ℤ) :
    Reduces (directed standard 0 i j m) (directedCode i j m) := by
  rw [directedCode, ZMod.natCast_mod, Nat.cast_pow, directed]
  split <;> exact (chart_correct _ _).pow _

theorem spokes_correct (s : Spoke) (p : Triple) (hp : p.a = 0) (k : Label) :
    Reduces (s.val standard p k) (spokes s p.b p.c k) := by
  rw [Spoke.val, hp, spokes, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
  exact ((directed_correct _ _ _).mul (directed_correct _ _ _)).mul (directed_correct _ _ _)

theorem inside_correct (d : Filling) (p : Triple) (hp : p.a = 0) :
    Reduces (d.val standard p) (inside p.b p.c d) := by
  cases d with
  | empty => rw [Filling.val,inside,Nat.cast_one]; exact Reduces.one
  | single s =>
    rw [Filling.val, inside, total_cast]
    exact Reduces.sum (spokes_correct s p hp)
  | pair u v n =>
    rw [Filling.val, inside, total_cast]
    apply Reduces.sum
    intro i
    rw [Nat.cast_mul, total_cast, Finset.mul_sum]
    apply Reduces.sum
    intro j
    rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ← mul_assoc, hp]
    exact ((spokes_correct u p hp i).mul (spokes_correct v p hp j)).mul
      ((chart_correct _ _).pow _)

theorem boundary_correct (p : Triple) (hp : p.a = 0) (n : ℤ) :
    Reduces (tau standard p ^ n) (directedCode p.b p.c n) := by
  have eq : tau standard p ^ n = directed standard 0 p.b p.c n := by
    rw [directed, ← hp]
    split
    · rename_i h
      rw [bond_off standard p.ab p.ac, ← zpow_natCast, Int.natCast_natAbs,
        abs_of_nonneg h, tau]
    · rename_i h
      have hi : phase standard p.a p.c p.b = (tau standard p)⁻¹ := by
        rw [inv_eq_of_mul_eq_one_right (tau_unit standard p), tau, phase_reverse]
      rw [bond_off standard p.ac p.ab, hi, ← zpow_natCast, Int.natCast_natAbs,
        abs_of_neg (not_le.mp h), inv_zpow, zpow_neg, inv_inv]
  rw [eq]
  exact directed_correct _ _ _

theorem check_eval (d : Diagram) (j : BasisLabels) :
    Reduces (d.val standard (orbitReps j)) (evaluate d (orbitReps j)) := by
  rw [evaluate, ZMod.natCast_mod, Nat.cast_mul, Diagram.val]
  exact (inside_correct _ _ (mark j)).mul (boundary_correct _ (mark j) _)

theorem rank_of_checks {n : ℕ} (d : Rows n) (ix : Fin 70 → Fin n)
    (a b : Packed.Lines) (ok : Packed.valid a b)
    (values : ∀ i j, evaluate (d (ix i)) (orbitReps j) = Packed.lane (b j) i.rev) :
    Independent d ix := by
  apply Reduces.lift (M := Restriction d ix) _ (Packed.left a) (Packed.multiply ok)
  intro i j
  have e := check_eval (d (ix i)) j
  rw [values] at e
  exact e

end Sic4.Anchor.Finite
