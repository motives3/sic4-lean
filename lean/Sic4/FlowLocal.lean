import Sic4.PoleReduction

/-! Local Gram identities for sums of directed graph monomials.
All endpoint labels may coincide. -/
noncomputable section
namespace Sic4.Flow

open Matrix Finset

def g (S : SIC) (i j : Label) : ℂ := overlap (S.v i) (S.v j)

variable (S : SIC)

@[simp] theorem diag (i : Label) : g S i i = 1 := S.unit i

theorem reverse (i j : Label) : star (g S i j) = g S j i := by
  rw [g, g, overlap, overlap, ← Matrix.star_dotProduct]

/-- The diagonal correction is needed for sums over all label maps. -/
theorem digon (i j : Label) :
    g S i j * g S j i = (1 : ℂ)/5 + 4/5 * (if i = j then 1 else 0) := by
  by_cases ij : i = j
  · subst j
    rw [diag, if_pos rfl]
    norm_num
  rw [if_neg ij, mul_zero, add_zero]
  exact S.reciprocal.angle i j ij

theorem one_path (i j : Label) :
    (∑ x, g S i x * g S x j) = 4 * g S i j :=
  S.reciprocal.gram_square (by norm_num) i j

theorem two_paths (i j k l : Label) :
    (∑ x, (g S i x * g S x j) * (g S k x * g S x l)) =
      (4 : ℂ)/5 * (g S i j * g S k l + g S i l * g S k j) := by
  have polar : 5 * (∑ x, (g S i x * g S x j) * (g S k x * g S x l)) =
      4 * (g S i l * g S k j) + 4 * g S i j * g S k l :=
    PoleReduction.polarized_gram S.reciprocal i j k l
  linear_combination polar / 5

/-- A five-row, five-column block factors through four coordinates. -/
theorem five_minor (a b : Fin 5 → Label) :
    (Matrix.of fun i j => g S (a i) (b j)).det = 0 := by
  let L : Matrix (Fin 5) (Fin 4) ℂ := Matrix.of fun i => star (S.v (a i))
  let R : Matrix (Fin 4) (Fin 5) ℂ := Matrix.of fun k j => S.v (b j) k
  have fac : (Matrix.of fun i j => g S (a i) (b j)) = L * R := by ext i j; rfl
  rw [fac]
  by_contra ne
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)
  have bound := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [Matrix.rank_of_isUnit _ unit, Fintype.card_fin, Fintype.card_fin] at bound
  exact (by decide : ¬ 5 ≤ 4) bound

/-- The alternating row-permutation sum still vanishes after multiplication
by an arbitrary common factor from the remaining edges. -/
theorem five_minor_weighted (a b : Fin 5 → Label) (c : ℂ) :
    (∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (c * ∏ j, g S (a (σ j)) (b j))) = 0 := by
  have h := congrArg (fun z : ℂ => c * z) (five_minor S a b)
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum, mul_zero] at h
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) h
  ring

end Sic4.Flow
