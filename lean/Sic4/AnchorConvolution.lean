import Sic4.AnchorColumns

/-! One product of two signed integers extracts a whole inner product.
Bounding the sum of absolute contributions also accounts for carries
from every lower digit. -/
namespace Sic4.Anchor.Conv
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def radix : ℤ := 2^320
def half : ℤ := 2^319
theorem radix_pos : 0 < radix := by decide +kernel
theorem twice : radix = 2*half := by decide +kernel

variable {n : ℕ}

def fwd (x : Fin n → ℤ) := ∑ i, x i * radix^i.val
def rev (x : Fin n → ℤ) := ∑ i, x i * radix^(n-i.val)

def center (n : ℕ) (z : ℤ) :=
  (((2*z + radix^n) / (2*radix^n) + half) % radix) - half

private theorem centered (t x q : ℤ) (hx : |x| < half)
    (h : |2 * (t - radix^n * (x + radix * q))| < radix^n) :
    center n t = x := by
  have pos := radix_pos
  have a : 0 < 2*radix^n := by positivity
  have eq : (2*t + radix^n) / (2*radix^n) = x + radix*q := by
    refine (Int.ediv_eq_iff_of_pos a).mpr ?_
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    constructor <;> linarith
  have off : 0 ≤ x + half ∧ x+half < radix := by
    obtain ⟨l,u⟩ := abs_lt.mp hx
    rw [twice]
    omega
  rw [center,eq,add_right_comm,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt off.1 off.2,add_sub_cancel_right]

private def high (x y : Fin n → ℤ) (i j : Fin n) : ℤ :=
  if j.val < i.val then x i * y j * radix^(i.val-j.val-1) else 0

private def lower (x y : Fin n → ℤ) (i j : Fin n) : ℤ :=
  if i.val < j.val then x i * y j * radix^(i.val+(n-j.val)) else 0

theorem decompose (x y : Fin n → ℤ) :
    fwd x * rev y =
      radix^n * ((∑ i, x i*y i) + radix * (∑ i, ∑ j, high x y i j)) +
      ∑ i, ∑ j, lower x y i j := by
  have diag : (∑ i, x i*y i) = ∑ i, ∑ j, (if i = j then x i*y j else 0) := by simp
  rw [diag]
  simp only [fwd,rev,sum_mul,mul_sum, ← sum_add_distrib]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold high lower
  rcases lt_trichotomy i.val j.val with h|h|h
  · rw [if_pos h, if_neg (not_lt.mpr h.le), if_neg (show i ≠ j from Fin.ne_of_val_ne h.ne),
      pow_add]
    ring
  · have eq := Fin.ext h
    subst j
    rw [if_pos rfl,if_neg (lt_irrefl _),if_neg (lt_irrefl _)]
    rw [show x i * radix^i.val * (y i * radix^(n-i.val)) =
        x i * y i * radix^(i.val+(n-i.val)) by rw [pow_add];ring,
      Nat.add_sub_of_le i.isLt.le]
    ring
  · rw [if_pos h,if_neg (not_lt.mpr h.le),if_neg (show i ≠ j from Fin.ne_of_val_ne h.ne')]
    have r : radix^i.val * radix^(n-j.val) =
        radix^n * (radix * radix^(i.val-j.val-1)) := by
      rw [← pow_add, ← pow_succ', ← pow_add]
      congr 1
      omega
    linear_combination x i * y j * r

theorem dot (x y : Fin n → ℤ)
    (h : (∑ i, |x i|) * (∑ i, |y i|) < half) :
    center n (fwd x * rev y) = ∑ i, x i * y i := by
  have hdot : |∑ i, x i * y i| < half := by
    apply lt_of_le_of_lt _ h
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => |y k|)
      (fun _ _ => abs_nonneg _) (mem_univ i)) (abs_nonneg _)
  let q := ∑ i, ∑ j, high x y i j
  apply centered _ _ q hdot
  rw [decompose]
  change |2 * (radix^n * (_ + radix * q) + _ - radix^n * (_ + radix * q))| < _
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)]
  have pos := radix_pos
  have each (i j : Fin n) : |lower x y i j| ≤ |x i| * |y j| * radix^(n-1) := by
    unfold lower
    split
    · rename_i h
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < radix^(i.val+(n-j.val)))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide +kernel : 1 ≤ radix)
        (by omega)) (by positivity)
    · rw [abs_zero]
      positivity
  by_cases hn : n = 0
  · subst n
    simp
  have e : |∑ i, ∑ j, lower x y i j| ≤
      (∑ i, |x i|) * (∑ j, |y j|) * radix^(n-1) := by
    simp only [sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => each i j))
  calc
    _ ≤ 2 * ((∑ i, |x i|) * (∑ j, |y j|) * radix^(n-1)) :=
      mul_le_mul_of_nonneg_left e (by norm_num)
    _ < 2 * (half * radix^(n-1)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h (by positivity)) (by norm_num)
    _ = _ := by
      rw [← mul_assoc,← twice, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

end Sic4.Anchor.Conv
