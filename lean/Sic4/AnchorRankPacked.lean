import Sic4.AnchorRank
import Mathlib.Algebra.BigOperators.Fin

/-! A modular inverse check with 22-bit lanes. Rows of the left matrix
are stored in increasing order and columns of the right matrix in
decreasing order. One natural-number product per entry suffices. -/
namespace Sic4.Anchor.Packed
open Finset Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

abbrev Lines := Fin 70 → ℕ
def base : ℕ := 4194304

private def digit (a i : ℕ) := (a / base ^ i) % base

def lane (a : ℕ) (i : Fin 70) := digit a i.val

def dotCode (a b : ℕ) := digit (a * b) 69 % 181

def left (a : Lines) : Matrix (Fin 70) (Fin 70) (ZMod 181) :=
  Matrix.of fun i k => (lane (a i) k : ZMod 181)

def right (b : Lines) : Matrix (Fin 70) (Fin 70) (ZMod 181) :=
  Matrix.of fun k j => (lane (b j) k.rev : ZMod 181)

def bounded (a : ℕ) : Prop := ∀ i : Fin 70, lane a i < 181

def valid (a b : Lines) : Prop :=
  (∀ i, bounded (a i)) ∧ (∀ j, bounded (b j)) ∧
  ∀ i j, dotCode (a i) (b j) = if i = j then 1 else 0

instance (a : ℕ) : Decidable (bounded a) := by unfold bounded; infer_instance

instance (a b : Lines) : Decidable (valid a b) := by unfold valid; infer_instance

private def part (b n : ℕ) := ∑ d ∈ range n, base^d * digit b d

private theorem split_part (b n : ℕ) : b = part b n + base^n * (b / base^n) := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have e : part b (n+1) = part b n + base^n * digit b n := sum_range_succ _ _
    rw [e, pow_succ, ← Nat.div_div_eq_div_mul, mul_assoc (base^n), add_assoc,
      ← mul_add, digit, Nat.mod_add_div]
    exact ih

private def coeff (a b d : ℕ) :=
  ∑ i ∈ range (d+1), digit a i * digit b (d-i)

private def low (a b n : ℕ) := ∑ d ∈ range n, base^d * coeff a b d

private theorem coeff_succ (a b d : ℕ) :
    coeff a b (d+1) = coeff (a / base) b d + a % base * digit b (d+1) := by
  have shift (i : ℕ) : digit a (i+1) = digit (a / base) i := by
    rw [digit, digit, pow_succ', Nat.div_div_eq_div_mul]
  unfold coeff
  rw [sum_range_succ']
  simp only [shift, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  simp [digit]

private theorem low_succ (a b n : ℕ) :
    low a b (n+1) = base * low (a / base) b n + a % base * part b (n+1) := by
  unfold low part
  rw [sum_range_succ', sum_range_succ' (fun d => base^d * digit b d)]
  rw [mul_add (a % base), Finset.mul_sum, Finset.mul_sum (s := range n) _ (a % base)]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [coeff_succ, pow_succ]
    ring
  · simp [coeff, digit]

private theorem split_product (a b n : ℕ) : ∃ t, a*b = low a b n + base^n * t := by
  induction n generalizing a with
  | zero => exact ⟨a*b, by simp [low]⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (a / base)
    refine ⟨t + a % base * (b / base^(n+1)), ?_⟩
    rw [low_succ]
    calc
      a*b = base * (a / base * b) + a % base * b := by
        rw [← mul_assoc, ← add_mul, Nat.div_add_mod]
      _ = base * (low (a / base) b n + base^n * t) +
          a % base * (part b (n+1) + base^(n+1) * (b / base^(n+1))) := by
        rw [ht, ← split_part]
      _ = _ := by ring

private theorem coeff_lt {a b d : ℕ} (ha : bounded a) (hb : bounded b) (hd : d < 70) :
    coeff a b d < base := by
  calc
    _ ≤ ∑ _ ∈ range (d+1), 180*180 := by
      refine sum_le_sum fun i hi => Nat.mul_le_mul ?_ ?_
      · exact Nat.le_of_lt_succ (ha ⟨i,lt_of_lt_of_le (mem_range.mp hi) hd⟩)
      · exact Nat.le_of_lt_succ (hb ⟨d-i,lt_of_le_of_lt (Nat.sub_le _ _) hd⟩)
    _ = (d+1) * (180*180) := by rw [sum_const,card_range,smul_eq_mul]
    _ < base := by unfold base; omega

private theorem low_lt {a b : ℕ} (ha : bounded a) (hb : bounded b)
    (n : ℕ) (hn : n ≤ 70) : low a b n < base^n := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    have e : low a b (n+1) = low a b n + base^n * coeff a b n := sum_range_succ _ _
    rw [e,pow_succ]
    calc
      _ < base^n + base^n * coeff a b n := Nat.add_lt_add_right (ih (by omega)) _
      _ = base^n * (coeff a b n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (coeff_lt ha hb hn)

private theorem extract {a b : ℕ} (ha : bounded a) (hb : bounded b) :
    digit (a * b) 69 = coeff a b 69 := by
  obtain ⟨t,ht⟩ := split_product a b 70
  have e : low a b 70 = low a b 69 + base^69 * coeff a b 69 := sum_range_succ _ _
  have pos : 0 < base^69 := pow_pos (by decide : 0 < base) _
  rw [digit, ht, e, show base^70 = base^69 * base from pow_succ _ _, add_assoc, mul_assoc,
    ← mul_add, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (low_lt ha hb 69 (by decide)),
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (coeff_lt ha hb (by decide))]

/-- Every contributing coefficient, including each one below the selected
lane, is bounded by 70 × 180². Thus the product gives the exact dot product. -/
theorem dot {a b : ℕ} (ha : bounded a) (hb : bounded b) :
    (dotCode a b : ZMod 181) =
      ∑ i : Fin 70, (lane a i : ZMod 181) * (lane b i.rev : ZMod 181) := by
  rw [dotCode, ZMod.natCast_mod, extract ha hb, coeff, ← Fin.sum_univ_eq_sum_range]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [lane, lane, Fin.val_rev, show 70 - (i.val + 1) = 69 - i.val by omega]

theorem multiply {a b : Lines} (h : valid a b) : left a * right b = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ k, (lane (a i) k : ZMod 181) * (lane (b j) k.rev : ZMod 181) = _
  rw [← dot (h.1 i) (h.2.1 j), h.2.2 i j]
  split <;> simp

end Sic4.Anchor.Packed
