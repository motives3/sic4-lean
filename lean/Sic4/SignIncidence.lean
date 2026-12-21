import Sic4.FixedBound
import Sic4.ShapeFiniteness

/-! A rank-one rectangle in a physical Gram matrix. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset

variable (S : SIC)

private theorem extract_labels (s : Finset Label) {k : ℕ} (h : k ≤ s.card) :
    ∃ a : Fin k → Label, Function.Injective a ∧ ∀ i, a i ∈ s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card s by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact h)
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

/-- At least two columns with proportional restrictions allow at most
six rows. Three such columns allow at most two rows. -/
theorem rank_one_rectangle (r c : Finset Label) (two : 2 ≤ c.card)
    (prop : ∀ x ∈ c, ∀ y ∈ c, ∃ t : ℂ, ∀ i ∈ r,
      overlap (S.v i) (S.v x) = t * overlap (S.v i) (S.v y)) :
    r.card ≤ 6 ∧ (3 ≤ c.card → r.card ≤ 2) := by
  have orth (x y : Label) (hx : x ∈ c) (hy : y ∈ c) :
      ∃ t : ℂ, ∀ i ∈ r, overlap (S.v i) (S.v x - t • S.v y) = 0 := by
    obtain ⟨t,ht⟩ := prop x hx y hy
    refine ⟨t,fun i hi => ?_⟩
    rw [overlap,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero]
    exact ht i hi
  constructor
  · by_contra! h
    obtain ⟨a,inj,mem⟩ := extract_labels c two
    obtain ⟨t,ht⟩ := orth _ _ (mem 0) (mem 1)
    have e : S.v (a 0) - t • S.v (a 1) = 0 := by
      apply S.orthogonal_seven r h
      intro i hi
      have z := congrArg star (ht i hi)
      rw [overlap,← Matrix.star_dotProduct,star_zero] at z
      exact z
    have d := sub_eq_zero.mp e
    have sc (v : Vec) : overlap v (S.v (a 0)) = t * overlap v (S.v (a 1)) := by
      rw [d,overlap,dotProduct_smul,smul_eq_mul]
      rfl
    have q := S.overlap_reciprocal (a 0) (a 1)
    rw [if_neg (inj.ne (by decide)),sc (S.v (a 1)),S.unit,mul_one,mul_comm,
      ← sc,S.unit] at q
    norm_num at q
  · intro three
    by_contra! h
    obtain ⟨a,ia,ma⟩ := extract_labels c three
    obtain ⟨b,ib,mb⟩ := extract_labels r (show 3 ≤ r.card by omega)
    obtain ⟨u,hu⟩ := orth _ _ (ma 1) (ma 0)
    obtain ⟨v,hv⟩ := orth _ _ (ma 2) (ma 0)
    exact S.no_three_orthogonal_differences a b ia ib u v
      (fun i => hu _ (mb i)) (fun i => hv _ (mb i))

end Sic4.SIC
