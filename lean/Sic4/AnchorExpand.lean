import Sic4.AnchorRowNorm

/-! Expand the 99-bit rows into two signed convolution factors. -/
namespace Sic4.Anchor.Data

open Conv Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def piece (z i : ℕ) : ℤ := (((z >>> (99*i)) % 2^99 : ℕ) : ℤ) - 2^98

def expandLeft : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,z => piece z 0 + (expandLeft n (z >>> 99) <<< 320)

def expandRight : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,z => (piece z 0 <<< (320*(n+1))) + expandRight n (z >>> 99)

theorem shift_piece (z i : ℕ) : piece z (i+1) = piece (z >>> 99) i := by
  rw [piece,piece,show 99*(i+1) = 99+99*i by omega,Nat.shiftRight_add]

theorem forward_correct (n z : ℕ) :
    expandLeft n z = fwd (fun j : Fin n => piece z j.val) := by
  induction n generalizing z with
  | zero => simp [expandLeft,fwd]
  | succ n ih =>
    rw [expandLeft,ih,Int.shiftLeft_eq,fwd,fwd,Fin.sum_univ_succ]
    simp only [Fin.val_succ,shift_piece,Fin.val_zero,pow_zero,mul_one,
      sum_mul, pow_succ,radix,mul_assoc]

theorem reverse_correct (n z : ℕ) :
    expandRight n z = rev (fun j : Fin n => piece z j.val) := by
  induction n generalizing z with
  | zero => simp [expandRight,rev]
  | succ n ih =>
    rw [expandRight,ih,Int.shiftLeft_eq,pow_mul,rev,rev,Fin.sum_univ_succ]
    simp only [Fin.val_succ,shift_piece,Fin.val_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,
      radix]

theorem norm_by_digits (p q : Fin 539 → ℤ) (hp : ∀ i, p i = expandLeft 539 (changeRows i))
    (hq : ∀ i, q i = expandRight 539 (changeRows i)) (k : ℕ) :
    square p q k = ∑ a, (decode k |>.dot parameter a)^2 :=
  square_eq p q (fun i => (hp i).trans (forward_correct _ _))
    (fun i => (hq i).trans (reverse_correct _ _)) k

end Sic4.Anchor.Data
