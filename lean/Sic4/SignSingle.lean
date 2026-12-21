import Sic4.SignLink
import Sic4.SignSpan
import Sic4.SignEnergy
import Sic4.SignCounting

/-! A single pair of common rows suffices under the four-column
independence condition on the physical input. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Classical

namespace SignPair
variable {S : SIC} {T : Matrix Label Label ℂ} {a b : Label}
    (h : SignPair S T a b)

include h in
theorem agreements :
    102 ≤ ∑ i : others a b, (univ.filter (link S T i)).card := by
  let D := S.signGram - T
  let f (i : Label) := (univ.filter (fun j => D i j ≠ 0)).card
  have rk := sign_pair_rank T h.rank h.ne h.rows h.cols
  have energy : ∑ i, f i ≤ 80 := S.flip_energy T h.rank h.diag h.pair h.sg rk
  have lost : ∑ i : others a b, f i ≤ 80 := by
    rw [← sum_subtype (others a b) (p := (· ∈ others a b)) (fun _ => Iff.rfl) f]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans energy
  have size := others_card h.ne
  have bound (i : others a b) : 13 ≤ (univ.filter (link S T i)).card + f i := by
    let A : Finset (others a b) := univ.erase i
    have eq : A.card = 13 := by
      unfold A
      rw [card_erase_of_mem (mem_univ i),card_univ,size]
    rw [← eq,← filter_card_add_filter_neg_card_eq_card (s := A) (link S T i)]
    apply Nat.add_le_add (card_le_card (filter_subset_filter _ (subset_univ _)))
    apply card_le_card_of_injOn Subtype.val
    · intro j hj
      obtain ⟨inA,ne⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mpr
        (fun e => ne ⟨(mem_erase.mp inA).1.symm,e.symm⟩)⟩
    · exact Subtype.val_injective.injOn
  have all := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_const,card_univ,size,smul_eq_mul,sum_add_distrib] at all
  omega

include h in
theorem unique_of_pivots (pivot : SignPivotProperty S T) : S.signGram = T := by
  by_contra diff
  have few := sign_directed_lt (link S T (a := a) (b := b))
    (fun _ _ e => ⟨e.1.symm,h.reverse e.2⟩) (fun _ e => e.1 rfl)
    (h.diamond pivot) (h.clique_bound pivot diff) (others_card h.ne)
  exact few.not_ge h.agreements

include h in
theorem unique (fs : S.FullSpark4) : S.signGram = T :=
  h.unique_of_pivots (fs.pivot T h.rank)

end SignPair
end Sic4.SIC
