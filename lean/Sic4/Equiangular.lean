import Sic4.Main
import Sic4.Reciprocal

/-! Enter the classification with an unspecified common squared angle. -/

noncomputable section
namespace Sic4
open Matrix
open scoped Matrix

variable (v : Label → Vec) (c : ℝ)
  (unit : ∀ i, overlap (v i) (v i) = 1)
  (eqang : ∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c)
  (hne : c ≠ 1)

include unit eqang hne in
theorem equiangular_angle : c = 1/5 := by
  let R : Reciprocal ℂ c := {
    u := v
    v := fun i => star (v i)
    unit := unit
    angle := by
      intro i j hij
      change overlap (v i) (v j) * overlap (v j) (v i) = _
      have rev : overlap (v j) (v i) = star (overlap (v i) (v j)) := by
        rw [overlap, overlap, ← Matrix.star_dotProduct]
      rw [rev, Complex.star_def, Complex.mul_conj, eqang i j hij]
    ne := by exact_mod_cast hne }
  have eq : 5 * c = 1 := by exact_mod_cast R.forced_angle
  linear_combination eq / 5

private theorem null_vector (x : Vec) (h : overlap x x = 0) : x = 0 := by
  have he : (∑ i, Complex.normSq (x i)) = 0 := by
    have hh := congrArg Complex.re h
    rw [overlap, dotProduct_comm, dotProduct, ← Complex.coe_reAddGroupHom, map_sum] at hh
    simpa only [Pi.star_apply, Complex.star_def, Complex.coe_reAddGroupHom, Complex.mul_conj,
      Complex.ofReal_re, Complex.zero_re] using hh
  funext i
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp he i
      (Finset.mem_univ _))

include unit eqang in
theorem distinct_angle (distinct : ∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) :
    c = 1/5 := by
  apply equiangular_angle v c unit eqang
  intro one
  let z := overlap (v 0) (v 1)
  have hz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    unfold z
    rw [eqang 0 1 (by decide), one, Complex.ofReal_one]
  have rev : overlap (v 1) (v 0) = star z := by
    unfold z
    rw [overlap, overlap, ← Matrix.star_dotProduct]
  apply distinct 0 1 (by decide) z
  apply sub_eq_zero.mp
  apply null_vector
  have t : star (z • v 0) = star z • star (v 0) := by funext i; simp
  unfold overlap
  rw [star_sub, t, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
  change overlap (v 1) (v 1) - z * overlap (v 1) (v 0) -
    (star z * overlap (v 0) (v 1) - z * (star z * overlap (v 0) (v 0))) = 0
  rw [unit, unit, rev, hz]
  change 1 - 1 - (star z * z - z * (star z * 1)) = 0
  ring

def equiangularSIC : SIC where
  v := v
  unit := unit
  angle i j hij := (eqang i j hij).trans (equiangular_angle v c unit eqang hne)

include unit eqang hne in
theorem equiangular_symmetry (U : Mat) (σ : Equiv.Perm Label)
    (hu : Uᴴ * U = 1)
    (act : ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • v (σ i))
    (moves : ∃ i, σ i ≠ i) :
    c = 1/5 ∧
    ∃ (e : Equiv.Perm Label) (V : Mat), Vᴴ * V = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ V *ᵥ v i = z • standard.v (e i) :=
  ⟨equiangular_angle v c unit eqang hne,
    ((equiangularSIC v c unit eqang hne).single_symmetry U σ hu act moves).1⟩

end Sic4
