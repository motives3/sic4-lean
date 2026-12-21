import Sic4.AnchorSegments
import Mathlib.Algebra.BigOperators.Fin

/-! A mask for simultaneous entry bounds on a row of the inverse residual.
The offset is chosen so that a signed error of magnitude below 2^50
leaves the top 45 bits of each lane equal to the same fixed word. -/
namespace Sic4.Anchor.Diag.Test
open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

variable {n : ℕ}

def radix : ℤ := 2^96

def pack (v : Fin n → ℤ) := ∑ i, v i * radix^i.val

def read (z : ℤ) (i : Fin n) : ℤ := (z / radix^i.val) % radix

private theorem pack_succ (v : Fin (n+1) → ℤ) :
    pack v = v 0 + radix * pack (fun i : Fin n => v i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem read_pack (v : Fin n → ℤ) (h : ∀ i, 0 ≤ v i ∧ v i < radix) (i : Fin n) :
    read (pack v) i = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [pack_succ]
    cases i using Fin.cases with
    | zero =>
      rw [read,Fin.val_zero,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (h 0).1 (h 0).2
    | succ i =>
      have hr : 0 < radix := by decide
      rw [read,Fin.val_succ,pow_succ',← Int.ediv_ediv hr.le, Int.add_mul_ediv_left _ _ hr.ne',
        Int.ediv_eq_zero_of_lt (h 0).1 (h 0).2, zero_add]
      exact ih (fun i => v i.succ) (fun i => h i.succ) i

private theorem pack_read_tail (z : ℤ) (m : ℕ) :
    pack (fun i : Fin m => read z i) + radix^m * (z / radix^m) = z := by
  induction m generalizing z with
  | zero => simp [pack]
  | succ m ih =>
    have hr : 0 < radix := by decide
    have e (i : Fin m) : read z i.succ = read (z / radix) i := by
      rw [read, read, Fin.val_succ, pow_succ', Int.ediv_ediv hr.le]
    rw [pack_succ,pow_succ',← Int.ediv_ediv hr.le]
    simp only [e]
    rw [mul_assoc, add_assoc, ← mul_add, ih, read, Fin.val_zero, pow_zero, Int.ediv_one,
      Int.emod_add_mul_ediv]

theorem pack_read (z : ℤ) (h : 0 ≤ z ∧ z < radix^n) :
    pack (fun i : Fin n => read z i) = z := by
  have t := pack_read_tail z n
  rwa [Int.ediv_eq_zero_of_lt h.1 h.2, mul_zero, add_zero] at t

def copies (n : ℕ) (u : ℕ) : ℕ :=
  (u * (2^(96*n)-1)) / (2^96-1)

theorem copies_eq (n u : ℕ) :
    (copies n u : ℤ) = pack (fun _ : Fin n => (u : ℤ)) := by
  have g : (2^96-1) * (∑ i : Fin n, 2^(96*i.val)) + 1 = (2:ℕ)^(96*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Nat.mul_succ,pow_add]
      simp only [Fin.coe_castSucc,Fin.val_last]
      rw [Nat.mul_add]
      rw [← Nat.add_right_comm]
      rw [ih]
      norm_num
      ring
  have h : copies n u = u * ∑ i : Fin n, (2:ℕ)^(96*i.val) := by
    unfold copies
    rw [← g,Nat.add_sub_cancel,← mul_assoc,mul_comm u, mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ)^96-1)]
  rw [h,pack,← mul_sum]
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,radix,pow_mul]

def nth (z : ℕ) (i : Fin 539) : ℕ := (z >>> (96 * i.val)) % 2^96

theorem nth_eq (z : ℕ) (i : Fin 539) : (nth z i : ℤ) = read z i := by
  unfold nth read
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_emod,Int.natCast_ediv]
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_mul,radix]

theorem same_digit (j : Fin 539) (z : ℕ) (hz : z < 2^96) :
    nth (copies 539 z) j = z := by
  apply Int.ofNat_inj.mp
  rw [nth_eq,copies_eq,read_pack]
  exact fun _ => ⟨Int.natCast_nonneg _,by unfold radix; exact_mod_cast hz⟩

def good (z : ℤ) : Prop :=
  z ≥ 0 ∧ z.toNat &&& copies 539 (2^96-2^51) = copies 539 (2^95)

instance (z) : Decidable (good z) := by unfold good; infer_instance

theorem high_bits (z : ℤ) (hz : good z) (i : Fin 539) :
    2^95 ≤ read z i ∧ read z i < 2^95+2^51 := by
  have a := congrArg (fun t => nth t i) hz.2
  dsimp only at a
  rw [show ∀ x y, nth (x &&& y) i = nth x i &&& nth y i by
        intro x y; unfold nth; rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow],
      same_digit _ _ (by decide),same_digit _ _ (by decide)] at a
  have h := congrArg (fun t : ℕ => t >>> 51) a
  dsimp only at h
  rw [Nat.shiftRight_and_distrib,
      show ((2^96-2^51 : ℕ) >>> 51) = 2^45-1 by decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at h
  have cap : nth z.toNat i < 2^96 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)] at h
  rw [← Int.toNat_of_nonneg hz.1, ← nth_eq]
  norm_num at h ⊢
  omega

end Sic4.Anchor.Diag.Test
