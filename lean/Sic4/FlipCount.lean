import Sic4.FlipGraph
import Sic4.FlipQuartet

/-! A changed pair of Gram matrices with two common rows would need
at least eighty ordered changes. -/
noncomputable section
namespace Sic4.SIC.SignPair
open Finset
open scoped Classical
variable {S : SIC} {T : Matrix Label Label ℂ} {a b : Label}
    (h : SignPair S T a b)

include h

theorem at_least_five (diff : S.signGram ≠ T) (x : Label) (hx : x ∈ others a b) :
    5 ≤ (S.changes T x).card := by
  obtain ⟨i,hi⟩ := h.changes_live diff hx
  obtain ⟨af,ae⟩ := S.flip_polar T h.rank h.diag h.pair h.sg a (fun j => (h.cols j).1) x
  have nz : 5 * S.signGram i a * S.signGram i x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (S.overlap_nonzero i a)) (S.overlap_nonzero i x)
  have size := (S.flip_size (S.changes T x) _ ⟨i,hi,nz⟩ ae).1
  by_contra! low
  obtain ⟨t,r⟩ := h.anchor_ratio x low.le
  exact S.flip_quartet (S.changes T x) (by omega) _ af ae h.ne t r

/-- At most two disjoint five-sets fit, and each occurs at most twice. -/
theorem few_five :
    ((others a b).filter fun i => (S.changes T i).card = 5).card ≤ 4 := by
  let L := (others a b).filter fun i => (S.changes T i).card = 5
  let U := L.image (S.changes T)
  have five (A) (ha : A ∈ U) : A.card = 5 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  have dis : U.toSet.PairwiseDisjoint id := by
    intro A ha B hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact h.same_or_disjoint x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne
  have cover : U.biUnion id ⊆ others a b := by
    intro i hi
    obtain ⟨B,hB,mem⟩ := mem_biUnion.mp hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hB
    exact h.changes_sub x mem
  have size := others_card h.ne
  rw [Fintype.card_coe] at size
  have cap := card_le_card cover
  rw [card_biUnion dis, size] at cap
  have count : (∑ A ∈ U, (id A).card) = U.card * 5 := by
    simp only [id_eq]
    rw [sum_congr rfl five, sum_const, smul_eq_mul]
  have low : L.card ≤ U.card * 2 := by
    rw [card_eq_sum_card_image (S.changes T) L]
    have eq : U.card * 2 = ∑ _A ∈ U, (2 : ℕ) := by rw [sum_const, smul_eq_mul]
    rw [eq]
    exact sum_le_sum fun A ha =>
      h.changes_fiber _ _ (five A ha) (fun _ hx => (mem_filter.mp hx).2)
  change L.card ≤ 4
  omega

theorem many_changes (diff : S.signGram ≠ T) :
    80 ≤ ∑ i, (S.changes T i).card := by
  let A := others a b
  let d := fun i => (S.changes T i).card
  have low : (∑ _i ∈ A, (6 : ℕ)) ≤
      ∑ i ∈ A, (d i + if d i = 5 then 1 else 0) := by
    apply sum_le_sum
    intro i hi
    have le : 5 ≤ d i := h.at_least_five diff i hi
    split <;> omega
  have size : A.card = 14 := by simpa only [A, Fintype.card_coe] using others_card h.ne
  rw [sum_const, smul_eq_mul, size, sum_add_distrib, sum_boole, Nat.cast_id] at low
  have few : (A.filter fun i => d i = 5).card ≤ 4 := h.few_five
  have bound : 80 ≤ ∑ i ∈ A, d i := by omega
  exact bound.trans (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.zero_le _))

end Sic4.SIC.SignPair
