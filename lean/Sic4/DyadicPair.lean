import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Sic4.DyadSeven
import Mathlib.Tactic.Ring

/-! The final obstruction in the unramified dyadic two-block case. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {F : Type} [Field F] [CharP F 2]

private def off (F : Type) [Field F] (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  1 + Matrix.of fun _ _ => 1

private theorem off_mul (n : ℕ) :
    off F n * off F n = 1 + Matrix.of fun _ _ => (n : F) := by
  let J : Matrix (Fin n) (Fin n) F := Matrix.of fun _ _ => 1
  change (1 + J) * (1 + J) = _
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,← add_assoc,add_assoc (1 : Matrix (Fin n) (Fin n) F) J J]
  have z : J + J = 0 := by ext; simp [CharTwo.add_self_eq_zero]
  rw [z,add_zero]
  congr 1
  ext i j
  simp [J,Matrix.mul_apply]

/-- Every factorization of the off-diagonal matrix of order seven
through six coordinates has identity reverse product. -/
theorem reverse_product (M : Matrix (Fin 7) (Fin 6) F)
    (L : Matrix (Fin 6) (Fin 7) F)
    (prod : ∀ i j, (M * L) i j = (if i = j then 0 else 1)) :
    L * M = 1 := by
  have eq : M * L = off F 7 := by
    ext i j
    rw [prod]
    by_cases h : i = j <;> simp [h,off,CharTwo.add_self_eq_zero]
  have six : off F 6 * off F 6 = 1 := by
    rw [off_mul,show (↑(6 : ℕ) : F) = 0 by
      exact (CharP.cast_eq_zero_iff F 2 6).mpr (by decide)]
    ext; simp
  have seven : M * L * (M * L) = M * L := by
    rw [eq,off_mul,show (↑(7 : ℕ) : F) = 1 by
      rw [show (7 : ℕ) = 6+1 by rfl,Nat.cast_add,Nat.cast_one,
        (CharP.cast_eq_zero_iff F 2 6).mpr (by decide),zero_add]]
    rfl
  let f : Fin 6 → Fin 7 := Fin.castSucc
  let A := M.submatrix f (Equiv.refl (Fin 6))
  let B := L.submatrix (Equiv.refl (Fin 6)) f
  have ab : A * B = off F 6 := by
    unfold A B
    rw [Matrix.submatrix_mul_equiv]
    ext i j
    simp [prod,off,Matrix.one_apply,f]
    split <;> simp_all [CharTwo.add_self_eq_zero]
  have lift : A * (L * M) * B = A * B := by
    have e := congrArg (fun X : Matrix (Fin 7) (Fin 7) F => X.submatrix f f) seven
    change (M * L * (M * L)).submatrix f f = (M * L).submatrix f f at e
    rw [← Matrix.mul_assoc,Matrix.mul_assoc M L M,
      ← Matrix.submatrix_mul_equiv _ _ f (Equiv.refl (Fin 6)) f,
      ← Matrix.submatrix_mul_equiv M (L * M) f (Equiv.refl (Fin 6)) (Equiv.refl (Fin 6)),
      ← Matrix.submatrix_mul_equiv M L f (Equiv.refl (Fin 6)) f] at e
    exact e
  have ba : B * off F 6 * A = 1 := by
    apply Matrix.mul_eq_one_comm.mp
    rw [← Matrix.mul_assoc, ab,six]
  calc
    L * M = (B * off F 6 * A) * (L * M) * (B * off F 6 * A) := by rw [ba,one_mul,mul_one]
    _ = B * off F 6 * (A * (L * M) * B) * off F 6 * A := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [lift,ab,Matrix.mul_assoc B,six,Matrix.mul_one,ba]

/-- The two squared factors of a divided block cannot be orthogonal.
The two unrestricted rank-one summands account for the two quotient maps. -/
theorem divided_block_impossible (u v a b : Fin 7 → F) (c : F)
    (orth : ∑ i, u i * v i = 0)
    (eq : ∀ i j, u i * b j + b i * u j + a i * v j + v i * a j +
      c * (u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2) = if i = j then 0 else 1) :
    False := by
  let M : Matrix (Fin 7) (Fin 6) F :=
    Matrix.of fun i => ![u i, b i, a i, v i, u i ^ 2, v i ^ 2]
  let L : Matrix (Fin 6) (Fin 7) F :=
    Matrix.of fun j i => ![b i, u i, v i, a i, c * v i ^ 2, c * u i ^ 2] j
  have rev := reverse_product M L (by
    intro i j
    rw [← eq, Matrix.mul_apply]
    simp [Fin.sum_univ_succ,M,L]
    ring)
  have last : ∑ i, c * v i ^ 2 * u i ^ 2 = 1 := by
    simpa [Matrix.mul_apply,M,L] using congrArg (fun Z => Z 4 4) rev
  have s : ∑ i, c * v i ^ 2 * u i ^ 2 = c * (∑ i, u i * v i) ^ 2 := by
    rw [show (∑ i, u i * v i) ^ 2 = ∑ i, (u i * v i) ^ 2 by
      simp [Fin.sum_univ_succ,add_sq,CharTwo.two_eq_zero],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [s,orth] at last
  simp at last

end Sic4.Dyadic
