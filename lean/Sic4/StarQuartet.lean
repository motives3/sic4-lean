import Sic4.LinkScore

/-! A closed set of three allowed neighbors forms a positive quartet. -/
namespace Sic4.Link
open Finset

theorem star_quartet {S : SIC} {a : Label} {A : Finset Label}
    (sub : ∀ b ∈ A, a ≠ b) (cnt : A.card = 3) (mem : ∀ b ∈ A, allowed S a b)
    (closed : ∀ b ∈ A, ∀ k ∈ away a b, x S a b k = 1 → k ∈ A) :
    S.IsStandard := by
  have pair (b c : Label) (hb : b ∈ A) (hc : c ∈ A) (bc : b ≠ c) :
      x S a b c = 1 := by
    have e : ((away a b).filter fun k => x S a b k = 1) = A.erase b := by
      apply eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨hw,one⟩ := mem_filter.mp hk
        exact mem_erase.mpr ⟨(mem_erase.mp hw).1,closed b hb k hw one⟩
      · rw [card_erase_of_mem hb,cnt,(mem b hb).two (sub b hb)]
    have hit : c ∈ A.erase b := mem_erase.mpr ⟨bc.symm,hc⟩
    rw [← e] at hit
    exact (mem_filter.mp hit).2
  obtain ⟨b,c,k,bc,bk,ck,e⟩ := card_eq_three.mp cnt
  have hb : b ∈ A := by simp [e]
  have hc : c ∈ A := by simp [e]
  have hk : k ∈ A := by simp [e]
  have ab := sub b hb
  have ac := sub c hc
  have ak := sub k hk
  have h := pair b c hb hc bc
  have u := pair b k hb hk bk
  have w := (x_swap_left S c a k).trans (pair c k hc hk ck)
  have link := link_one _ _ _ (phase_normSq S a b k ab ak bk) (phase_normSq S b c k bc bk ck)
    (phase_normSq S c a k ac.symm ck ak) (fan_prod S a b c k ak bk ck ab ac bc h) u
  exact standard_fan S a b c k ak bk ck ab ac bc h u (link.trans w) w

end Sic4.Link
