import Sic4.FiveCompare
import Sic4.FiveSurjectionProof
import Sic4.SixTen

/-! A sufficient recognition test using five marked rays. -/
noncomputable section
namespace Sic4.Five
open Matrix Sic4.Six Finset

def regularTest (S : SIC) (t : I → Label) : Prop :=
  (base t).card = 5 ∧ ∃ z w : Vec, boundary (Six.measure S t) z w ∧ onto S t z w

theorem reach_seven (S T : SIC) (t : I → Label) (h : regularTest S t)
    (agree : base t ⊆ S.common T) : 7 ≤ (S.common T).card := by
  obtain ⟨card,z,w,b,q⟩ := h
  exact seven_of_certificate S T t z w card b (certificate_direct S t card z w q) agree

theorem five_determines (S : SIC) (fs : S.FullSpark4) (t : I → Label)
    (h : regularTest S t) : determines S (base t) :=
  fun T agree => Seven.seven_common S T fs (reach_seven S T t h agree)

/-- The four remaining labels give six unordered pairs. -/
theorem six_entries (S : SIC) (fs : S.FullSpark4) (t : I → Label)
    (h : regularTest S t) (a : Label) (ha : a ∈ base t) :
    ((base t).erase a).card = 4 ∧
    (S.IsStandard ↔ ∃ τ : Equiv.Perm Label, Six.ten S (base t) a τ) := by
  refine ⟨by rw [card_erase_of_mem ha,h.1],⟨?_,?_⟩⟩
  · intro standard
    obtain ⟨τ,v⟩ := standard_matches S standard (base t) a
    exact ⟨τ,(ten_iff S _ a τ).mpr v⟩
  · rintro ⟨τ,v⟩
    exact standard_of_mirror S _ (five_determines S fs t h)
      (mirror_of_triples S fs _ (by rw [h.1]; decide) a τ ((ten_iff S _ a τ).mp v))

theorem obstruction (S : SIC) (fs : S.FullSpark4) (ns : ¬ S.IsStandard) :
    (∀ t, ¬ regularTest S t) ∨ ∃ B : Finset Label, B.card = 5 ∧ determines S B ∧
      ∀ a ∈ B, ∀ τ : Equiv.Perm Label, ¬ Six.ten S B a τ := by
  by_cases e : ∃ t, regularTest S t
  · obtain ⟨t,h⟩ := e
    exact Or.inr ⟨_,h.1,five_determines S fs _ h,fun a ha τ c =>
      ns ((six_entries S fs t h a ha).2.mpr ⟨τ,c⟩)⟩
  · exact Or.inl (not_exists.mp e)

end Sic4.Five
