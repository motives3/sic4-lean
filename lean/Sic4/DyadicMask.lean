import Sic4.DyadicDeviation

/-! A divided square sum for lifts of a binary indicator. -/
namespace Sic4.Dyadic
open Finset

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- If the sum of an indicator lift is divisible by four and the entries
off its support are divisible by four, its square sum has zero correction
after subtracting the support size, dividing by four and reducing. -/
theorem mask_square (φ : R →+* F) (s : Finset (Fin 16)) (P : Fin 16 → R)
    (onMask : ∀ i ∈ s, ∃ d : R, P i = 1 + 2 * d)
    (offMask : ∀ i, i ∉ s → ∃ d : R, P i = 4 * d)
    (total : (4 : R) ∣ ∑ i, P i) :
    ∃ e : R, φ e = 0 ∧ (∑ i, (P i)^2) = (s.card : R) + 4 * e := by
  let m (i : Fin 16) : R := if i ∈ s then 1 else 0
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  have digits (i : Fin 16) :
      ∃ d : R, P i = m i + 2 * d ∧ φ (m i * d) = φ d := by
    by_cases h : i ∈ s
    · obtain ⟨d, hd⟩ := onMask i h
      exact ⟨d, by simp [m, h, hd]⟩
    · obtain ⟨d, hd⟩ := offMask i h
      refine ⟨2 * d, ?_, ?_⟩
      · rw [hd, show m i = 0 by simp [m, h]]
        ring
      · simp [m, h, map_ofNat, two]
  choose d hd rd using digits
  have count : (∑ i, m i) = (s.card : R) := by
    unfold m
    rw [← sum_filter]
    simp
  obtain ⟨t, ht⟩ := total
  simp_rw [hd] at ht
  rw [sum_add_distrib, count, ← mul_sum] at ht
  have even : 2 ∣ s.card := by
    apply (CharP.cast_eq_zero_iff F 2 s.card).mp
    rw [show (4 : R) = 2 * 2 by ring] at ht
    simpa [map_ofNat, two] using congrArg φ ht
  obtain ⟨k, hk⟩ := even
  have half : (k : R) + (∑ i, d i) = 2 * t := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    rw [hk, Nat.cast_mul, Nat.cast_ofNat] at ht
    linear_combination ht
  have residue : φ (∑ i, d i) = (k : F) := by
    have eq : (k : F) + φ (∑ i, d i) = 0 := by
      simpa [map_ofNat, two] using congrArg φ half
    rw [← CharTwo.sub_eq_add, sub_eq_zero] at eq
    exact eq.symm
  have idem (n : ℕ) : (n : F)^2 = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_sq, ih, two, zero_mul, zero_mul, add_zero, one_pow]
  refine ⟨(∑ i, m i * d i) + ∑ i, (d i)^2, ?_, ?_⟩
  · have matchSum : φ (∑ i, m i * d i) = φ (∑ i, d i) := by
      rw [map_sum, map_sum]
      exact sum_congr rfl fun i _ => rd i
    rw [map_add, matchSum, sum_sq_mod, residue, idem, CharTwo.add_self_eq_zero]
  · rw [← count, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd]
    by_cases h : i ∈ s <;> simp only [m, h, if_true, if_false] <;> ring

end Sic4.Dyadic
