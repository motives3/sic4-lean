import Sic4.DyadicPair
import Mathlib.Tactic.LinearCombination

/-! The second quotient at eight labels with a binary first factor. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {F : Type} [Field F] [CharP F 2]

/-- At seven coordinates a binary direction in the first alternating quotient
forces the other direction to have zero sum off its support. The hypothesis
is the second quotient after a rank-two pivot and a rank-one remainder. -/
theorem binary_direction_sum (p q a b u v : Fin 7 → F)
    (bin : ∀ i, q i ^ 2 = q i)
    (eq : ∀ i j, p i * a j + a i * p j + q i * b j + b i * q j +
      u i * v j + v i * u j + (p i ^ 2 * q j ^ 2 + q i ^ 2 * p j ^ 2) =
      if i = j then 0 else 1) :
    (∑ i, p i * (1 - q i)) = 0 := by
  let M : Matrix (Fin 7) (Fin 6) F :=
    Matrix.of fun i => ![p i, a i, q i, b i + p i ^ 2, u i, v i]
  let L : Matrix (Fin 6) (Fin 7) F :=
    Matrix.of fun j i => ![a i, p i, b i + p i ^ 2, q i, v i, u i] j
  have prod : ∀ i j, (M * L) i j = (if i = j then 0 else 1) := by
    intro i j
    rw [← eq, bin i, bin j, Matrix.mul_apply]
    simp [Fin.sum_univ_succ,M,L]
    ring
  have rev := reverse_product M L prod
  have orth : (∑ i, p i * q i) = 0 := by
    simpa [Matrix.mul_apply,M,L] using congrArg (fun Z => Z 1 2) rev
  have fix : L * (M * L) = L := by
    rw [← Matrix.mul_assoc,rev,Matrix.one_mul]
  have entry := congrArg (fun Z => Z 1 0) fix
  change (L * (M * L)) 1 0 = L 1 0 at entry
  rw [Matrix.mul_apply] at entry
  have total : (∑ i, p i) = 0 := by
    simp [Fin.sum_univ_succ,prod,L] at entry ⊢
    linear_combination entry + CharTwo.add_self_eq_zero (p 0)
  simp_rw [mul_sub,mul_one]
  rw [sum_sub_distrib,total,orth,sub_zero]

/-- Three opposite pairs and three diagonal entries in the second
quotient force the entire sum to be 6 modulo 4. -/
theorem triple_sum_mod_four {R : Type} [CommRing R]
    (D : Matrix (Fin 3) (Fin 3) R) (diag : ∀ i, D i i = 1)
    (rev : ∀ i j, i ≠ j → D i j + D j i + 4 * D i j * D j i = 1) :
    (4 : R) ∣ (∑ i, ∑ j, D i j) - 6 := by
  refine ⟨-(D 0 1 * D 1 0 + D 0 2 * D 2 0 + D 1 2 * D 2 1), ?_⟩
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one,
    show Fin.succ (1 : Fin 2) = 2 by rfl, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  linear_combination diag 0 + diag 1 + diag 2 +
    rev 0 1 (by decide) + rev 0 2 (by decide) + rev 1 2 (by decide)

end Sic4.Dyadic
