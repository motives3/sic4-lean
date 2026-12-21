import Sic4.FlipFour
import Sic4.FlipSize

/-! Rigidity for three supports of the same polarized column.
Linearity separates their intersection from the two differences. -/

namespace Sic4.SIC
open Finset

variable (S : SIC)

/-- The restriction of a column to a support satisfies the full
polarized equation, including the rows outside the support. -/
def PolarPart (f : Label → ℂ) (A : Finset Label) : Prop :=
  ∀ i : Label, (∑ j ∈ A, 5 * S.signGram i j ^ 2 * f j) = if i ∈ A then 8 * f i else 0

theorem polar_minimum (ns : ¬ S.IsStandard) (f : Label → ℂ) (nz : ∀ i, f i ≠ 0)
    {A : Finset Label} (pa : S.PolarPart f A) (na : A.Nonempty) : 5 ≤ A.card := by
  have eig (i) (hi : i ∈ A) :
      ∑ j ∈ A.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i := by
    have e := pa i
    rw [if_pos hi, ← add_sum_erase _ _ hi, show S.signGram i i = 1 from S.unit i] at e
    linear_combination e
  obtain ⟨i,hi⟩ := na
  obtain ⟨low,flat⟩ := S.flip_size A f ⟨i,hi,nz i⟩ eig
  by_contra! small
  have four : A.card = 4 := by omega
  obtain ⟨z,_,hz⟩ := flat four
  apply ns
  apply S.flip_four A four (fun j => z * f j) hz
  intro k hk
  calc
    _ = z * ∑ j ∈ A.erase k, 5 * S.signGram k j ^ 2 * f j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [eig k hk]; ring

private theorem polar_inter (f : Label → ℂ) {A B : Finset Label}
    (pa : S.PolarPart f A) (pb : S.PolarPart f B)
    (pc : S.PolarPart f ((A ∪ B) \ (A ∩ B))) : S.PolarPart f (A ∩ B) := by
  intro i
  have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have e := pc i
  rw [sum_sdiff_eq_sub sub] at e
  have u : (∑ j ∈ A ∪ B, 5 * S.signGram i j ^ 2 * f j) +
      (∑ j ∈ A ∩ B, 5 * S.signGram i j ^ 2 * f j) =
      (if i ∈ A then 8 * f i else 0) + (if i ∈ B then 8 * f i else 0) := by
    rw [sum_union_inter, pa i, pb i]
  by_cases ia : i ∈ A <;> by_cases ib : i ∈ B <;>
    simp [ia,ib] at e u ⊢ <;> linear_combination (u - e) / 2

private theorem polar_sdiff (f : Label → ℂ) {A C : Finset Label}
    (pa : S.PolarPart f A) (pc : S.PolarPart f C) (sub : C ⊆ A) :
    S.PolarPart f (A \ C) := by
  intro i
  rw [sum_sdiff_eq_sub sub, pa i, pc i]
  by_cases ic : i ∈ C
  · simp [ic,sub ic]
  simp [ic]

/-- Nonempty supports of size at most nine coincide if their symmetric
difference also has size at most nine and satisfies the same equation. -/
theorem polar_parts (ns : ¬ S.IsStandard) (f : Label → ℂ) (nz : ∀ i, f i ≠ 0)
    (A B : Finset Label) (pa : S.PolarPart f A) (pb : S.PolarPart f B)
    (pc : S.PolarPart f ((A ∪ B) \ (A ∩ B))) (ma : A.card ≤ 9) (mb : B.card ≤ 9)
    (mc : ((A ∪ B) \ (A ∩ B)).card ≤ 9) (na : A.Nonempty) (nb : B.Nonempty) : A = B := by
  have inter : (A ∩ B).Nonempty := by
    have la := S.polar_minimum ns f nz pa na
    have lb := S.polar_minimum ns f nz pb nb
    have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
    rw [card_sdiff_of_subset sub] at mc
    have e := card_union_add_card_inter A B
    exact card_pos.mp (by omega)
  have pi := S.polar_inter f pa pb pc
  have li := S.polar_minimum ns f nz pi inter
  have same (X : Finset Label) (px : S.PolarPart f X) (mx : X.card ≤ 9)
      (sub : A ∩ B ⊆ X) : A ∩ B = X := by
    apply eq_of_subset_of_card_le sub
    by_contra! small
    have n : (X \ (A ∩ B)).Nonempty :=
      card_pos.mp (by rw [card_sdiff_of_subset sub]; omega)
    have low := S.polar_minimum ns f nz (S.polar_sdiff f px pi sub) n
    rw [card_sdiff_of_subset sub] at low
    omega
  exact (same A pa ma inter_subset_left).symm.trans (same B pb mb inter_subset_right)

end Sic4.SIC
