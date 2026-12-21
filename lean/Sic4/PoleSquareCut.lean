import Sic4.PoleCut

/-!
A bordered minor in a directed four-block configuration. The two
opposite off-cycle profiles enter only through a product of differences.
-/

namespace Sic4.PoleSquare
open Matrix

variable {I F : Type*}

section Identity
variable [CommRing F]

def link (r v P Q : I → F) (i i' j j' : I) : F :=
  (r i * P i' - r i' * P i) * (Q j * v j' - Q j' * v j)

@[simp] theorem link_zero_P (r v Q : I → F) (i i' j j' : I) :
    link r v 0 Q i i' j j' = 0 := by simp [link]

@[simp] theorem link_zero_Q (r v P : I → F) (i i' j j' : I) :
    link r v P 0 i i' j j' = 0 := by simp [link]

def square (D : I → I → F) (r v P Q : I → F) (i i' j j' : I) (b c d f g h z : F) :
    Matrix (Fin 5) (Fin 5) F :=
  !![D i j, D i j', r i * b, P i, 0;
     D i' j, D i' j', r i' * b, P i', 0;
     0, 0, 0, c * d, z;
     Q j, Q j', 0, 0, f * g;
     h * v j, h * v j', 0, 0, 0]

private theorem detFour (M : Matrix (Fin 4) (Fin 4) F)
    (h₀ : M 1 0 = 0) (h₁ : M 1 1 = 0) (h₂ : M 0 3 = 0)
    (h₃ : M 2 2 = 0) (h₄ : M 3 2 = 0) (h₅ : M 3 3 = 0) :
    M.det = M 1 2 * M 2 3 * (M 0 0 * M 3 1 - M 0 1 * M 3 0) +
      M 1 3 * M 0 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row _ 1]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero, Fin.succ_zero_eq_one,
    h₀, h₁, mul_zero, zero_mul, zero_add, Matrix.det_fin_three]
  change (-1:F) ^ (1 + 2 : ℕ) * M 1 2 *
      (M 0 0 * M 2 1 * M 3 3 - M 0 0 * M 2 3 * M 3 1 - M 0 1 * M 2 0 * M 3 3 +
       M 0 1 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 1 - M 0 3 * M 2 1 * M 3 0) +
      (-1:F) ^ (1 + 3 : ℕ) * M 1 3 *
      (M 0 0 * M 2 1 * M 3 2 - M 0 0 * M 2 2 * M 3 1 - M 0 1 * M 2 0 * M 3 2 +
       M 0 1 * M 2 2 * M 3 0 + M 0 2 * M 2 0 * M 3 1 - M 0 2 * M 2 1 * M 3 0) = _
  rw [h₂,h₃,h₄,h₅]
  ring

private theorem detFive (M : Matrix (Fin 5) (Fin 5) F)
    (h₂ : M 2 2 = 0) (h₃ : M 3 2 = 0) (h₄ : M 4 2 = 0) :
    M.det = M 0 2 * (M.submatrix (0 : Fin 5).succAbove (2 : Fin 5).succAbove).det -
      M 1 2 * (M.submatrix (1 : Fin 5).succAbove (2 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_column _ 2]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero]
  change (-1:F) ^ (0 + 2 : ℕ) * M 0 2 * _ + ((-1:F) ^ (1 + 2 : ℕ) * M 1 2 * _ +
    ((-1:F) ^ (2 + 2 : ℕ) * M 2 2 * _ + ((-1:F) ^ (3 + 2 : ℕ) * M 3 2 * _ +
    (-1:F) ^ (4 + 2 : ℕ) * M 4 2 * _))) = _
  rw [h₂,h₃,h₄]
  simp only [mul_zero, zero_mul, add_zero]
  change (-1:F) ^ (0 + 2 : ℕ) * M 0 2 *
      (M.submatrix (0 : Fin 5).succAbove (2 : Fin 5).succAbove).det +
    (-1:F) ^ (1 + 2 : ℕ) * M 1 2 *
      (M.submatrix (1 : Fin 5).succAbove (2 : Fin 5).succAbove).det = _
  ring

/-- Laplace expansion in the third column splits the five-by-five
determinant into the two terms of the cut. -/
theorem det_square (D : I → I → F) (r v P Q : I → F) (i i' j j' : I) (b c d f g h z : F) :
    (square D r v P Q i i' j j' b c d f g h z).det =
      b * h * (z * link r v P Q i i' j j' -
        c * g * (d * f * PoleCut.border D r v i i' j j')) := by
  rw [detFive _ rfl rfl rfl,
    detFour _ rfl rfl rfl rfl rfl rfl, detFour _ rfl rfl rfl rfl rfl rfl]
  change r i * b * (c*d * (f*g) * (D i' j * (h*v j') - D i' j' * (h*v j)) +
      z * P i' * (Q j * (h*v j') - Q j' * (h*v j))) -
    r i' * b * (c*d * (f*g) * (D i j * (h*v j') - D i j' * (h*v j)) +
      z * P i * (Q j * (h*v j') - Q j' * (h*v j))) = _
  unfold link PoleCut.border
  ring

end Identity

/-- Rank at most four forces the cut relation. Only the two external
pivots b and h need be nonzero. -/
theorem square_cut [Field F] (D : I → I → F) (r v P Q : I → F) (i i' j j' : I)
    (b c d f g h z : F) (hr : (square D r v P Q i i' j j' b c d f g h z).rank ≤ 4)
    (hb : b ≠ 0) (hh : h ≠ 0) :
    (c * g) * ((d * f) * PoleCut.border D r v i i' j j') = z * link r v P Q i i' j j' := by
  have hd : (square D r v P Q i i' j j' b c d f g h z).det = 0 := by
    by_contra he
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hr
    exact (by decide : ¬ 5 ≤ 4) hr
  rw [det_square] at hd
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (mul_ne_zero hb hh))).symm

end Sic4.PoleSquare
