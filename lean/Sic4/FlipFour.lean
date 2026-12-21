import Sic4.SignRows
import Sic4.Recognition

/-! Equality in the four-label support bound forces a real quartet. -/

namespace Sic4.SIC
open Finset

private theorem flat_sum_three (A : Finset Label) (size : A.card = 3)
    (u : Label → ℂ) (z : ℂ) (unit : ∀ i ∈ A, Complex.normSq (u i) = 1)
    (nz : Complex.normSq z = 1) (total : ∑ i ∈ A, u i = 3 * z) :
    ∀ i ∈ A, u i = z := by
  have zero : ∑ i ∈ A, Complex.normSq (u i - z) = 0 := by
    simp only [Complex.normSq_sub, nz, sum_sub_distrib, sum_add_distrib,
      sum_congr rfl unit, sum_const, size, ← mul_sum]
    rw [← Complex.coe_reAddGroupHom, ← map_sum, ← sum_mul, total, mul_assoc,
      Complex.mul_conj, nz]
    norm_num
  intro i hi
  apply sub_eq_zero.mp
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp zero i hi)

variable (S : SIC)

/-- Every row has three summands of modulus one. Equality makes each
summand equal to the phase at that row, so conjugation of Gram entries
is a diagonal change of gauge on the four labels. -/
theorem flip_four_labels (B : Finset Label) (size : B.card = 4) (f : Label → ℂ)
    (flat : ∀ i ∈ B, Complex.normSq (f i) = 1)
    (eig : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i) :
    ∃ b : Fin 4 → Label, Function.Injective b ∧ (∀ i, b i ∈ B) ∧
      ∀ i j, (S.triple (b 0) (b i) (b j)).im = 0 := by
  have adj (i j) (hi : i ∈ B) (hj : j ∈ B) :
      S.signGram i j * f j = star (S.signGram i j) * f i := by
    by_cases h : i = j
    · subst j
      rw [show S.signGram i i = 1 from S.unit i, star_one]
    have units (k) (hk : k ∈ B.erase i) :
        Complex.normSq (5 * S.signGram i k ^ 2 * f k) = 1 := by
      have a : Complex.normSq (S.signGram i k) = 1/5 :=
        S.angle i k (mem_erase.mp hk).1.symm
      rw [map_mul, map_mul, map_pow, flat k (mem_erase.mp hk).2, a, Complex.normSq_ofNat]
      norm_num
    have eq := flat_sum_three (B.erase i) (by rw [card_erase_of_mem hi, size])
      _ _ units (flat i hi) (eig i hi) j (mem_erase.mpr ⟨Ne.symm h, hj⟩)
    have norm : S.signGram i j * star (S.signGram i j) = 1/5 := by
      rw [Complex.star_def, Complex.mul_conj,
        show Complex.normSq (S.signGram i j) = 1/5 from S.angle i j h]
      norm_num
    apply mul_left_cancel₀ (show S.signGram i j ≠ 0 from S.overlap_nonzero i j)
    rw [← mul_assoc, ← mul_assoc, norm]
    linear_combination eq / 5
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card B by rw [Fintype.card_fin, Fintype.card_coe, size])
  let b : Fin 4 → Label := fun i => (e i).val
  have mem (i) : b i ∈ B := (e i).property
  have nz : f (b 0) ≠ 0 := by
    intro h
    have u := flat (b 0) (mem 0)
    rw [h, map_zero] at u
    exact zero_ne_one u
  refine ⟨b, Subtype.val_injective.comp e.injective, mem, ?_⟩
  intro i j
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def]
  symm
  apply mul_right_cancel₀ nz
  let G := S.signGram
  change G (b 0) (b i) * G (b i) (b j) * G (b j) (b 0) * f (b 0) =
    star (G (b 0) (b i) * G (b i) (b j) * G (b j) (b 0)) * f (b 0)
  rw [star_mul, star_mul]
  linear_combination
    G (b 0) (b i) * G (b i) (b j) * adj _ _ (mem j) (mem 0) +
    star (G (b j) (b 0)) * G (b 0) (b i) * adj _ _ (mem i) (mem j) +
    star (G (b j) (b 0)) * star (G (b i) (b j)) * adj _ _ (mem 0) (mem i)

/-- The real quartet on the given support recognizes the standard SIC. -/
theorem flip_four (B : Finset Label) (size : B.card = 4) (f : Label → ℂ)
    (flat : ∀ i ∈ B, Complex.normSq (f i) = 1)
    (eig : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i) :
    S.IsStandard := by
  obtain ⟨b, hb, _, h⟩ := S.flip_four_labels B size f flat eig
  exact S.standard_iff_real.mpr ⟨b, hb, h⟩

end Sic4.SIC
