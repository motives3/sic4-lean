import Sic4.AnchorColumns

/-!
# Testing all residuals of one diagonal measurement

The two signed tests add the same offset to every lane. The preliminary
bound keeps each shifted digit inside a single 416-bit lane. Bit 414
then detects whether its signed residual is above the lower cutoff.
-/

namespace Sic4.Anchor.Measure
open Finset Columns

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

/-- A common word in all lanes, computed as a geometric sum. -/
def copies (n u : ℕ) : ℕ := u * ((1 <<< (416*n))-1) / (2^416-1)

theorem copies_eq (n u : ℕ) :
    (copies n u : ℤ) = join (fun _ : Fin n => (u : ℤ)) := by
  have g : (2^416-1) * (∑ i : Fin n, 2^(416*i.val)) + 1 = (2:ℕ)^(416*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Nat.mul_succ,pow_add]
      simp only [Fin.coe_castSucc,Fin.val_last]
      rw [Nat.mul_add,← Nat.add_right_comm,ih]
      norm_num
      ring
  have h : copies n u = u * ∑ i : Fin n, (2:ℕ)^(416*i.val) := by
    unfold copies
    rw [Nat.shiftLeft_eq,one_mul,← g,Nat.add_sub_cancel,← mul_assoc,mul_comm u,
      mul_assoc,Nat.mul_div_cancel_left _ (by decide +kernel : 0 < (2:ℕ)^416-1)]
  rw [h,join,← mul_sum]
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,base,pow_mul]

def nth (z : ℕ) (i : Fin 539) : ℕ := (z >>> (416 * i.val)) % 2^416

theorem nth_eq (z : ℕ) (i : Fin 539) : (nth z i : ℤ) = lane z i := by
  unfold nth lane
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_emod,Int.natCast_ediv]
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_mul,base]

theorem same_digit (j : Fin 539) (z : ℕ) (hz : z < 2^416) :
    nth (copies 539 z) j = z := by
  apply Int.ofNat_inj.mp
  rw [nth_eq,copies_eq,read_join]
  exact fun _ => ⟨Int.natCast_nonneg _,by unfold base; exact_mod_cast hz⟩

def offset : ℤ := copies 539 (2^414+4320*2^223)

def test (z : ℤ) : Prop :=
  z ≥ 0 ∧ z.toNat &&& copies 539 (2^416-2^414) = copies 539 (2^414)

instance (z) : Decidable (test z) := by unfold test; infer_instance

def good (z : ℤ) : Prop := test (offset + z) ∧ test (offset - z)

instance (z) : Decidable (good z) := by unfold good; infer_instance

theorem high_bits (z : ℤ) (hz : test z) (i : Fin 539) :
    2^414 ≤ lane z i ∧ lane z i < 2^415 := by
  have a := congrArg (fun t => nth t i) hz.2
  dsimp only at a
  rw [show ∀ x y, nth (x &&& y) i = nth x i &&& nth y i by
        intro x y; unfold nth; rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow],
      same_digit _ _ (by decide +kernel),same_digit _ _ (by decide +kernel)] at a
  have h := congrArg (fun t : ℕ => t >>> 414) a
  dsimp only at h
  rw [Nat.shiftRight_and_distrib,
      show ((2^416-2^414 : ℕ) >>> 414) = 2^2-1 by decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at h
  have cap : nth z.toNat i < 2^416 := Nat.mod_lt _ (by decide +kernel)
  rw [Nat.mod_eq_of_lt (by omega)] at h
  rw [← Int.toNat_of_nonneg hz.1, ← nth_eq]
  norm_num at h ⊢
  omega

/-- A successful pair of tests gives a uniform bound on the signed
entries of the measurement residual, including either endpoint. -/
theorem shrink (w : Fin 539 → ℤ) (z : ℤ) (hw : ∀ a, |w a| ≤ 2^405)
    (hz : z = Columns.join w) (h : good z) (a : Fin 539) :
    |w a| ≤ 4320 * 2^223 := by
  let c : ℤ := 2^414+4320*2^223
  have bound (i : Fin 539) : 0 ≤ c + w i ∧ c + w i < base := by
    have := abs_le.mp (hw i)
    unfold c base
    omega
  have bound' (i : Fin 539) : 0 ≤ c - w i ∧ c - w i < base := by
    have := abs_le.mp (hw i)
    unfold c base
    omega
  have off : offset = Columns.join (fun _ : Fin 539 => c) := by
    rw [offset,copies_eq]
    simp only [c,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  have add : offset + z = Columns.join (fun i => c + w i) := by
    simp only [off,hz,Columns.join,add_mul,sum_add_distrib]
  have sub : offset - z = Columns.join (fun i => c - w i) := by
    simp only [off,hz,Columns.join,sub_mul,sum_sub_distrib]
  have lo := (high_bits _ h.1 a).1
  have hi := (high_bits _ h.2 a).1
  rw [add,read_join _ bound] at lo
  rw [sub,read_join _ bound'] at hi
  unfold c at lo hi
  rw [abs_le]
  omega

end Sic4.Anchor.Measure
