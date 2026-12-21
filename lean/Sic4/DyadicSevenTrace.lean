import Sic4.DyadicQuartet
import Sic4.DyadicDeviation

/-! The second elementary sum on a seven-label alternating quotient. -/
namespace Sic4.Dyadic
open Finset

variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
private theorem weighted_total (p : Fin 7 → F) (H : Fin 7 → Fin 7 → F)
    (sym : ∀ i j, i ≠ j → H i j + H j i = p i * p j) :
    (∑ i, ∑ j, H i j) = (∑ i, H i i) + pairs univ p := by
  have split : pairs univ p =
      (∑ i, ∑ j, if i < j then H i j else 0) +
      (∑ i, ∑ j, if j < i then H i j else 0) := by
    conv_rhs => rhs; rw [sum_comm]
    simp only [pairs, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [if_pos h, if_pos h, if_pos h, sym i j (ne_of_lt h)]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  rw [split, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have diag : H i i = ∑ j, if i = j then H i j else 0 := by simp
  rw [diag, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]

/-- A binary second direction and prescribed diagonal force the second
elementary sum of the first direction to vanish on the seven labels. -/
theorem seven_trace (p z a b u v : Fin 7 → F) (bin : ∀ i, z i^2 = z i)
    (diag : ∀ i, p i*a i + z i*b i + u i*v i = 1)
    (eq : ∀ i j, p i*a j + a i*p j + z i*b j + b i*z j + u i*v j + v i*u j +
      (p i^2*z j + z i*p j^2) = if i=j then 0 else 1) :
    pairs (univ : Finset (Fin 7)) p = 0 := by
  let M : Matrix (Fin 7) (Fin 6) F :=
    Matrix.of fun i => ![p i, a i, z i, b i + p i^2, u i, v i]
  let L : Matrix (Fin 6) (Fin 7) F :=
    Matrix.of fun j i => ![a i, p i, b i + p i^2, z i, v i, u i] j
  have rev := reverse_product M L (by
    intro i j
    rw [← eq, Matrix.mul_apply]
    simp [Fin.sum_univ_succ, M, L]
    ring)
  have pz : (∑ i, p i * z i) = 0 := by
    simpa [Matrix.mul_apply, M, L] using congrArg (fun Z => Z 1 2) rev
  have pu : (∑ i, p i * u i) = 0 := by
    simpa [Matrix.mul_apply, M, L] using congrArg (fun Z => Z 1 4) rev
  have pp : (∑ i, p i ^ 2) = 0 := by
    simpa [Matrix.mul_apply, M, L, pow_two] using congrArg (fun Z => Z 1 0) rev
  let H (i j : Fin 7) :=
    p i ^ 2 * (p j * a j) + p i * z i * (p j * (b j + p j^2)) + p i * u i * (p j * v j)
  have all : (∑ i, ∑ j, H i j) = 0 := by
    simp only [H, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pp, pz, pu, zero_mul,
      add_zero]
  have sym (i j) (ij : i ≠ j) : H i j + H j i = p i * p j := by
    have e := eq i j
    rw [if_neg ij] at e
    dsimp only [H]
    linear_combination p i * p j * e
  have fourth : (∑ i, ((p i * z i)^2)^2) = 0 := by
    have first : (∑ i, (p i * z i)^2) = 0 := by
      simpa [pz] using sum_sq_mod (RingHom.id F) univ (fun i => p i * z i)
    calc
      _ = (∑ i, (p i * z i)^2)^2 := sum_sq_mod (RingHom.id F) univ (fun i => (p i * z i)^2)
      _ = 0 := by rw [first]; simp
  have tr : (∑ i, H i i) = 0 := by
    have term (i) : H i i = p i^2 + ((p i*z i)^2)^2 := by
      dsimp only [H]
      rw [mul_pow, bin i, mul_pow, bin i]
      linear_combination p i^2 * diag i
    simp_rw [term]
    rw [sum_add_distrib, pp, fourth, add_zero]
  rw [weighted_total p H sym, tr, zero_add] at all
  exact all

end Sic4.Dyadic
