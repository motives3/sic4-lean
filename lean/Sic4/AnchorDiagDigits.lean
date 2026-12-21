import Sic4.AnchorDiagDigitsBound
import Sic4.AnchorDiagMask
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Norm bounds for the integer diagonal witness

The square-sum check works one 96-bit lane at a time. To handle the
signed sum of all rows we add the packed integers first. The row bounds
ensure that none of the 539 sums of biased digits can carry.
-/

namespace Sic4.Anchor.DiagDigits
open Finset Diag.Test
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem squares (n x b : ℕ) :
    (ssq b n x : ℤ) =
    ∑ i : Fin n, ((((x >>> (96 * i.val)) % 2^96 : ℕ) : ℤ) - (b : ℤ)) ^ 2 := by
  induction n generalizing x with
  | zero => simp [ssq]
  | succ n ih =>
    rw [ssq, Fin.sum_univ_succ, Nat.cast_add, ih]
    have shift (i : Fin n) : x >>> (96 * i.succ.val) =
        x >>> 96 >>> (96 * i.val) := by
      rw [Fin.val_succ, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
    simp only [shift, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero]
    congr 1
    rw [Nat.cast_mul]
    have he (u : ℕ) : ((u - b + (b - u) : ℕ) : ℤ) = |(u : ℤ) - b| := by
      rcases le_total u b with h | h
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_nonneg (by omega)]
        omega
    rw [he, ← sq, sq_abs]

private theorem squares_lane (x : ℕ) :
    (ssq (2^40) 539 x : ℤ) = ∑ k, lane x k ^ 2 := by
  rw [squares]
  simp only [Nat.cast_pow, Nat.cast_ofNat, lane]

theorem aRow_lt (i : Fin 637) : aRow i < 2^(96*539) := (checks_all i).1

theorem A_norm (i : Fin 637) : (∑ k, A i k ^ 2) ≤ 2^64 := by
  change (∑ k, lane (aRow i) k ^ 2) ≤ _
  rw [← squares_lane]
  exact_mod_cast (checks_all i).2.1

theorem B_norm (i : Fin 637) : (∑ k, B k i ^ 2) ≤ 165^2 * 2^64 := by
  change (∑ k, lane (bCol i) k ^ 2) ≤ _
  rw [← squares_lane]
  exact_mod_cast (checks_all i).2.2

theorem A_bound32 (i : Fin 637) (k : Fin 539) : |A i k| ≤ 2^32 := by
  apply le_of_sq_le_sq _ (by decide)
  rw [sq_abs]
  exact (single_le_sum (f := fun j => A i j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ k)).trans ((A_norm i).trans (by decide))

theorem A_bound (i : Fin 637) (k : Fin 539) : |A i k| ≤ 2^38 :=
  (A_bound32 i k).trans (by decide)

theorem B_bound (k : Fin 539) (i : Fin 637) : |B k i| ≤ 2^40 := by
  apply le_of_sq_le_sq _ (by decide)
  rw [sq_abs]
  exact (single_le_sum (f := fun j => B j i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ k)).trans ((B_norm i).trans (by decide))

private def total : ℕ := (List.ofFn aRow).sum
private def sums (j : Fin 539) : ℤ := ∑ i, Diag.Test.read (aRow i) j

private theorem total_eq : (total : ℤ) = pack sums := by
  have ea (i : Fin 637) :
      pack (fun j : Fin 539 => Diag.Test.read (aRow i) j) = aRow i := by
    refine pack_read _ ⟨Int.natCast_nonneg _, ?_⟩
    unfold radix
    rw [← pow_mul]
    exact_mod_cast aRow_lt i
  rw [total, List.sum_ofFn, Nat.cast_sum]
  calc
    _ = ∑ i, pack (fun j : Fin 539 => Diag.Test.read (aRow i) j) :=
      sum_congr rfl fun i _ => (ea i).symm
    _ = _ := by
      simp only [pack,sums,sum_mul]
      exact sum_comm

private theorem sums_lt (k : Fin 539) : 0 ≤ sums k ∧ sums k < radix := by
  have e (i : Fin 637) : 0 ≤ Diag.Test.read (aRow i) k ∧
      Diag.Test.read (aRow i) k ≤ 2^41 := by
    rw [← nth_eq]
    have h := abs_le.mp (A_bound i k)
    change -(2^38 : ℤ) ≤ (nth (aRow i) k : ℤ) - 2^40 ∧
      (nth (aRow i) k : ℤ) - 2^40 ≤ 2^38 at h
    omega
  constructor
  · exact sum_nonneg fun i _ => (e i).1
  · refine (sum_le_sum (s := univ) (fun i _ => (e i).2)).trans_lt ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    decide

private theorem sum_lane (k : Fin 539) :
    (nth total k : ℤ) - ((637 * 2^40 : ℕ) : ℤ) = ∑ i, A i k := by
  rw [nth_eq, total_eq, read_pack sums sums_lt]
  change sums k - _ = ∑ i, ((nth (aRow i) k : ℤ) - 2^40)
  simp only [sum_sub_distrib,nth_eq,sums,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]

private theorem check_total : 900^2 * ssq (637 * 2^40) 539 total ≤ 2^64 := by
  decide +kernel

theorem A_total : 900^2 * (∑ k, (∑ i, A i k)^2) ≤ 2^64 := by
  have h : (ssq (637 * 2^40) 539 total : ℤ) = ∑ k, (∑ i, A i k)^2 := by
    rw [squares]
    exact sum_congr rfl fun k _ => congrArg (fun z : ℤ => z^2) (sum_lane k)
  rw [← h]
  exact_mod_cast check_total

end Sic4.Anchor.DiagDigits
