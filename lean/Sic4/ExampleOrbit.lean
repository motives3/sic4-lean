import Sic4.Example
import Sic4.OrderBound
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Two monomial transformations act transitively on the standard SIC.
The coordinate three-cycle fixes the first line. -/

noncomputable section
namespace Sic4.Walsh
open Complex Matrix
open scoped Matrix

def cycle : Equiv.Perm Label where
  toFun := ![0, 2, 3, 1, 10, 8, 9, 11, 15, 13, 12, 14, 4, 6, 7, 5]
  invFun := ![0, 3, 1, 2, 12, 15, 13, 14, 5, 6, 4, 7, 10, 9, 11, 8]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def switch : Equiv.Perm Label where
  toFun := ![4, 5, 6, 7, 1, 0, 3, 2, 13, 12, 15, 14, 8, 9, 10, 11]
  invFun := ![5, 4, 7, 6, 0, 1, 2, 3, 12, 13, 14, 15, 9, 8, 11, 10]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def phase : Label → ℂ := ![1, 1, -1, -1, I, I, -I, -I, I, I, -I, -I, 1, 1, -1, -1]

def rot : Mat := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]

def twist : Mat := !![0, I, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -I, 0]

theorem rot_unitary : rotᴴ * rot = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rot, Matrix.mul_apply, Fin.sum_univ_succ, one_apply]

theorem twist_unitary : twistᴴ * twist = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twist, Matrix.mul_apply, Fin.sum_univ_succ, one_apply, Complex.star_def]

theorem rot_apply (x : Vec) : rot *ᵥ x = ![x 0, x 3, x 1, x 2] := by
  funext i
  fin_cases i <;> simp [rot, mulVec, dotProduct, Fin.sum_univ_succ]

theorem twist_apply (x : Vec) : twist *ᵥ x = ![I * x 1, x 0, x 3, -I * x 2] := by
  funext i
  fin_cases i <;> simp [twist, mulVec, dotProduct, Fin.sum_univ_succ]

private def ix : Label → Index := ![(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]

private theorem decode_explicit (i : Label) : decode i = ix i := by
  fin_cases i <;> rfl

theorem phase_unit (i : Label) : normSq (phase i) = 1 := by
  fin_cases i <;> norm_num [phase]

set_option maxHeartbeats 2000000 in
theorem rot_action (x : ℝ) (i : Label) :
    rot *ᵥ raw x (decode i) = raw x (decode (cycle i)) := by
  rw [rot_apply, decode_explicit, decode_explicit]
  fin_cases i <;>
    simp [cycle, ix, raw, seed, masked, sgn]

set_option maxHeartbeats 2000000 in
theorem twist_action (x : ℝ) (i : Label) :
    twist *ᵥ raw x (decode i) = phase i • raw x (decode (switch i)) := by
  rw [twist_apply, decode_explicit, decode_explicit]
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [switch, phase, ix, raw, seed, masked, sgn]

theorem cycle_mem : cycle ∈ standard.symmetryGroup := by
  refine ⟨rot, rot_unitary, fun i => ⟨1, by simp, ?_⟩⟩
  change rot *ᵥ ((normalizer : ℂ) • raw amplitude (decode i)) =
    (1 : ℂ) • ((normalizer : ℂ) • raw amplitude (decode (cycle i)))
  rw [mulVec_smul, rot_action, one_smul]

theorem switch_mem : switch ∈ standard.symmetryGroup := by
  refine ⟨twist, twist_unitary, fun i => ⟨phase i, phase_unit i, ?_⟩⟩
  change twist *ᵥ ((normalizer : ℂ) • raw amplitude (decode i)) =
    phase i • ((normalizer : ℂ) • raw amplitude (decode (switch i)))
  rw [mulVec_smul, twist_action, smul_comm]

open MulAction

variable {G : Subgroup (Equiv.Perm Label)}

/-- Explicit words sending the first label to each of the sixteen labels. -/
theorem reaches (c : cycle ∈ G) (b : switch ∈ G) (i : Label) :
    ∃ g : G, g • (0 : Label) = i := by
  let C : G := ⟨cycle, c⟩
  let B : G := ⟨switch, b⟩
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨B * B, rfl⟩
  · exact ⟨C * B * B, rfl⟩
  · exact ⟨C * C * B * B, rfl⟩
  · exact ⟨B, rfl⟩
  · exact ⟨B * B * B, rfl⟩
  · exact ⟨B * C * B * B, rfl⟩
  · exact ⟨B * C * C * B * B, rfl⟩
  · exact ⟨C * B * B * B, rfl⟩
  · exact ⟨C * B * C * B * B, rfl⟩
  · exact ⟨C * B, rfl⟩
  · exact ⟨B * B * C * B, rfl⟩
  · exact ⟨C * C * B, rfl⟩
  · exact ⟨B * C * B * B * B, rfl⟩
  · exact ⟨C * B * B * C * B, rfl⟩
  · exact ⟨B * C * B, rfl⟩

theorem transitive (c : cycle ∈ G) (b : switch ∈ G) : IsPretransitive G Label := by
  constructor
  intro i j
  obtain ⟨h,hh⟩ := reaches c b i
  obtain ⟨k,hk⟩ := reaches c b j
  exact ⟨k * h⁻¹, by rw [MulAction.mul_smul, ← hh, inv_smul_smul, hk]⟩

theorem cycle_order : orderOf cycle = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  · intro h
    have hh := DFunLike.congr_fun h (1 : Label)
    exact (by decide : (2 : Label) ≠ 1) hh

theorem stabilizer_lower (c : cycle ∈ G) :
    3 ∣ Nat.card (stabilizer G (0 : Label)) := by
  let g : G := ⟨cycle, c⟩
  have h : g ∈ stabilizer G (0 : Label) := by
    exact mem_stabilizer_iff.mpr rfl
  have ho : orderOf g = 3 := by rw [← Subgroup.orderOf_coe]; exact cycle_order
  rw [← ho]
  exact (stabilizer G (0 : Label)).orderOf_dvd_natCard h

theorem card_lower (c : cycle ∈ G) (b : switch ∈ G) : 48 ∣ Nat.card G := by
  haveI := transitive c b
  have e := Nat.card_congr (orbitProdStabilizerEquivGroup G (0 : Label))
  have card : Nat.card Label = 16 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_prod, orbit_eq_univ, Nat.card_univ, card] at e
  rw [← e]
  exact mul_dvd_mul_left 16 (stabilizer_lower c)

end Sic4.Walsh

namespace Sic4
open Walsh MulAction

theorem standard_transitive : IsPretransitive standard.symmetryGroup Label :=
  Walsh.transitive cycle_mem switch_mem

theorem standard_symmetry_lower : 48 ∣ Nat.card standard.symmetryGroup :=
  card_lower cycle_mem switch_mem

theorem standard_symmetry_order : Nat.card standard.symmetryGroup = 48 :=
  Nat.dvd_antisymm standard.symmetry_order_dvd standard_symmetry_lower

theorem standard_stabilizer_order (i : Label) :
    Nat.card (stabilizer standard.symmetryGroup i) = 3 := by
  haveI := standard_transitive
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup standard.symmetryGroup i)
  have card : Nat.card Label = 16 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_prod, orbit_eq_univ, Nat.card_univ, card, standard_symmetry_order] at h
  omega

theorem standard_generators :
    Subgroup.closure ({cycle, switch} : Set (Equiv.Perm Label)) = standard.symmetryGroup := by
  have incl : Subgroup.closure ({cycle, switch} : Set (Equiv.Perm Label)) ≤
      standard.symmetryGroup := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases (show g = cycle ∨ g = switch from hg) with h | h
    · exact h.symm ▸ cycle_mem
    · exact h.symm ▸ switch_mem
  apply Subgroup.eq_of_le_of_card_ge incl
  rw [standard_symmetry_order]
  exact Nat.le_of_dvd Nat.card_pos (card_lower (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)))

end Sic4
