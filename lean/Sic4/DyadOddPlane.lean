import Sic4.DyadOddBudget
import Sic4.DyadAlternatives

/-! Extracting a mixed plane when the component size bound can be
sharp at six and twelve labels. -/

namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical

/-- Local moment, size and deletion bounds on the proper summands
of a nontrivial split force a mixed plane on at most sixteen labels. -/
theorem odd_plane {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F}
    (h : Restrictions N) (sp : Splits N) (total : Fintype.card ι ≤ 16)
    (prop : ∀ H : Set ι, H.Nonempty → (Hᶜ : Set ι).Nonempty →
      Disjoint (space N H) (space N Hᶜ) → Bound N H 1 →
      Moments N H ∧ (2 * finrank F (space N H) ≤ H.toFinset.card ∧
        (2 * finrank F (space N H) = H.toFinset.card →
          H.toFinset.card = 6 ∨ H.toFinset.card = 12)) ∧
      2 ≤ finrank F (rows N Hᶜ) ∧ 2 ≤ finrank F (cols N Hᶜ)) :
    ∃ H, MixedPlane N H := by
  obtain ⟨U,W,e,u,w,d⟩ := sp
  obtain ⟨P,parts,cover,size,dis⟩ := flatten_split h.row h.col
    (decompose h.row h.col U) (decompose h.row h.col W) u w e d
  have local_bounds (H) (hH : H ∈ P) :=
    prop H (parts H hH).1 (parts H hH).2.2.1 (parts H hH).2.2.2 (parts H hH).2.1
  have mixed : ∃ H ∈ P, 2 ≤ finrank F (rows N H) ∧ 2 ≤ finrank F (cols N H) := by
    by_contra none
    apply h.no_shared cover
    intro H hH
    refine ⟨(local_bounds H hH).1,?_⟩
    rw [← rows_rank,← cols_rank]
    by_contra! low
    exact none ⟨H,hH,low.1,low.2⟩
  have many : 2 ≤ P.card := by
    obtain ⟨H,hH,_⟩ := mixed
    obtain ⟨i,hi⟩ := (parts H hH).2.2.1
    obtain ⟨G,hG,ig⟩ := cover i
    exact Finset.one_lt_card.mpr ⟨G,hG,H,hH,fun eq => hi (eq ▸ ig)⟩
  -- With two parts, each is exactly the complement of the other.
  have two (k : P.card = 2) (H : Set ι) (hH : H ∈ P) :
      2 ≤ finrank F (rows N H) ∧ 2 ≤ finrank F (cols N H) := by
    obtain ⟨G,hG⟩ := Finset.card_eq_one.mp (show (P.erase H).card = 1 by
      rw [Finset.card_erase_of_mem hH,k])
    have eg : G ∈ P.erase H := by rw [hG]; exact Finset.mem_singleton_self _
    obtain ⟨ne,g⟩ := Finset.mem_erase.mp eg
    have eq : H = Gᶜ := by
      ext i
      constructor
      · exact fun hi hi' => Set.disjoint_left.mp (dis G g H hH ne) hi' hi
      · intro hi
        obtain ⟨A,hA,ia⟩ := cover i
        by_cases same : A = H
        · exact same ▸ ia
        have mem := Finset.mem_erase.mpr ⟨same,hA⟩
        rw [hG, Finset.mem_singleton] at mem
        exact (hi (mem ▸ ia)).elim
    rw [eq]
    exact (local_bounds G g).2.2
  obtain ⟨row,col⟩ := deletion_totals h cover
  obtain ⟨H,hH,r,c,s⟩ := odd_budget P (fun H => finrank F (rows N H))
    (fun H => finrank F (cols N H)) (fun H => finrank F (space N H))
    (fun H => H.toFinset.card) (fun H hH => dims_pos h (parts H hH).1)
    (fun H hH => (parts H hH).2.1) (fun H hH => (local_bounds H hH).2.1)
    (size.trans_le total) row col two many mixed
  obtain ⟨inside,_,outside,sep⟩ := parts H hH
  exact ⟨H,inside,outside,sep,(local_bounds H hH).1,r,c,s⟩

end Sic4.DyadSplit
