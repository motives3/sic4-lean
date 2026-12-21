import Sic4.AnchorErrorsTransform
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact parallel evaluation of a rational row

One signed integer linear combination computes a row of numerators for
all parameter directions. Subtract the input bias before multiplying and
add the output bias before reading the digits. Individual digits of the
final integer then lie in the unsigned range, including for negative dots.
-/

namespace Sic4.Anchor.Round.Lanes
open Finset

set_option maxRecDepth 8192

variable {n : ℕ}

def radix : ℤ := 1461501637330902918203684832716283019655932542976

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

def input (A : Fin n → ℤ) (k a : Fin n) : ℤ := read (A k) a - 2^100

def encoded (r : Row (Fin n)) (A : Fin n → ℤ) : ℤ :=
  pack (fun _ : Fin n => 2^159) +
  ∑ l, r.coeff l * (A l - pack (fun _ : Fin n => 2^100))

def mix (r : Row (Fin n)) (A : Fin n → ℤ) (a : Fin n) : ℤ :=
  read (encoded r A) a - 2^159

private theorem encode_eq (r : Row (Fin n)) (A : Fin n → ℤ)
    (ht : ∀ l, 0 ≤ A l ∧ A l < radix^n) :
    encoded r A = pack (fun a => 2^159 + r.dot (input A) a) := by
  have h (l : Fin n) : A l - pack (fun _ : Fin n => 2^100) = pack (input A l) := by
    unfold input
    change A l - _ = ∑ a : Fin n, (read (A l) a - 2^100) * radix^a.val
    simp only [sub_mul,sum_sub_distrib]
    change A l - _ = pack (fun i : Fin n => read (A l) i) - _
    rw [pack_read _ (ht l)]
    rfl
  simp only [encoded,h]
  simp only [pack,Row.dot,mul_sum,add_mul,sum_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem mix_eq (r : Row (Fin n)) (A : Fin n → ℤ)
    (ht : ∀ l, 0 ≤ A l ∧ A l < radix^n)
    (hx : ∀ l a, |input A l a| ≤ 2^100) (hc : (∑ l, |r.coeff l|) * 2^100 < 2^159)
    (a : Fin n) :
    mix r A a = r.dot (input A) a := by
  have digit (j : Fin n) :
      0 ≤ 2^159 + r.dot (input A) j ∧ 2^159 + r.dot (input A) j < radix := by
    have bound : |r.dot (input A) j| < 2^159 := by
      unfold Row.dot
      apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt _ hc)
      rw [sum_mul]
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx l j) (abs_nonneg _)
    rw [abs_lt] at bound
    unfold radix
    norm_num at bound ⊢
    omega
  rw [mix,encode_eq _ _ ht,read_pack _ digit]
  omega

end Sic4.Anchor.Round.Lanes
