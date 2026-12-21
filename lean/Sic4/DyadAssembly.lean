import Sic4.DyadPiece
import Sic4.DyadFourBudget
import Sic4.DyadPure

/-! Possible numbers of pieces in a decomposition of a strict witness. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {P : Finset (Set ι)}

structure Assembly (N : Matrix ι ι F) (P : Finset (Set ι)) : Prop where
  core : Restrictions N
  pieces : ∀ H ∈ P, Piece N H
  cover : ∀ i, ∃ H ∈ P, i ∈ H
  budget : (∑ H ∈ P, H.toFinset.card) ≤ 16
  dis : ∀ U ∈ P, ∀ W ∈ P, U ≠ W → Disjoint U W

theorem Assembly.pos (p : Assembly N P) (H : Set ι) (hH : H ∈ P) :
    1 ≤ finrank F (rows N H) ∧ 1 ≤ finrank F (cols N H) :=
  dims_pos p.core (p.pieces H hH).inside

theorem Assembly.factor (p : Assembly N P) (H : Set ι) (hH : H ∈ P) :
    finrank F (rows N H) + finrank F (cols N H) ≤ finrank F (space N H) + 1 :=
  (p.pieces H hH).factor

theorem Assembly.size (p : Assembly N P) (H : Set ι) (hH : H ∈ P) :
    2 * finrank F (space N H) + 1 ≤ H.toFinset.card :=
  (p.pieces H hH).size

/-- Two pieces are complements. The deletion tests bound both ranks
of each piece from below, even when the numbers of labels differ. -/
theorem Assembly.two_low (p : Assembly N P) (k : P.card = 2)
    (H : Set ι) (hH : H ∈ P) :
    2 ≤ finrank F (rows N H) ∧ 2 ≤ finrank F (cols N H) := by
  obtain ⟨G,hG⟩ := Finset.card_eq_one.mp (show (P.erase H).card = 1 by
    rw [Finset.card_erase_of_mem hH,k])
  have eg : G ∈ P.erase H := by rw [hG]; exact Finset.mem_singleton_self _
  obtain ⟨ne,g⟩ := Finset.mem_erase.mp eg
  have eq : H = Gᶜ := by
    ext i
    constructor
    · exact fun hi hi' => Set.disjoint_left.mp (p.dis G g H hH ne) hi' hi
    · intro hi
      obtain ⟨W,hw,wi⟩ := p.cover i
      by_cases e : W = H
      · exact e ▸ wi
      have hw' := Finset.mem_erase.mpr ⟨e,hw⟩
      rw [hG, Finset.mem_singleton] at hw'
      exact (hi (hw' ▸ wi)).elim
  rw [eq]
  exact ⟨(p.pieces G g).otherRow,(p.pieces G g).otherCol⟩

theorem Assembly.two_plane (p : Assembly N P) (k : P.card = 2) :
    ∃ H ∈ P, MixedPlane N H := by
  obtain ⟨H,hH,r,c,s⟩ := two_budget P (fun H => finrank F (rows N H))
    (fun H => finrank F (cols N H)) (fun H => finrank F (space N H))
    (fun H => H.toFinset.card) p.factor p.size p.budget (p.two_low k) k
  have a := p.pieces H hH
  exact ⟨H,hH,a.inside,a.outside,a.sep,a.moments,r,c,s⟩

theorem Assembly.no_five (p : Assembly N P) (k : P.card = 5) : False := by
  obtain ⟨row,col⟩ := deletion_totals p.core p.cover
  have one := five_budget P (fun H => finrank F (rows N H))
    (fun H => finrank F (cols N H)) (fun H => finrank F (space N H))
    (fun H => H.toFinset.card) p.pos p.factor p.size p.budget row col k
  apply p.core.no_pure p.cover
  intro H hH
  obtain ⟨r,c⟩ := one H hH
  dsimp only at r c
  rw [rows_rank] at r
  rw [cols_rank] at c
  exact ⟨(p.pieces H hH).moments,r.le,c.le⟩

theorem Assembly.count (p : Assembly N P) : P.card = 2 ∨ P.card = 4 := by
  obtain ⟨row,col⟩ := deletion_totals p.core p.cover
  have ne : P.Nonempty := by
    obtain ⟨i,_⟩ := p.core.cycle
    obtain ⟨H,hH,_⟩ := p.cover i
    exact ⟨H,hH⟩
  rcases count_budget P (fun H => finrank F (rows N H))
    (fun H => finrank F (cols N H)) (fun H => finrank F (space N H))
    (fun H => H.toFinset.card) p.pos p.factor p.size p.budget row col ne with k|k|k|k
  · obtain ⟨H,e⟩ := Finset.card_eq_one.mp k
    have hH : H ∈ P := by rw [e]; exact Finset.mem_singleton_self _
    obtain ⟨i,hi⟩ := (p.pieces H hH).outside
    obtain ⟨G,hg,ig⟩ := p.cover i
    rw [e,Finset.mem_singleton] at hg
    exact (hi (hg ▸ ig)).elim
  · exact .inl k
  · exact .inr k
  · exact (p.no_five k).elim

end Sic4.DyadSplit
namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleMoments PolePartition Matrix DyadSplit Module
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- Any initial split can be refined into proper direct summands
satisfying the factor inequality, with no bound assumed on either side. -/
theorem StrictLeading.assembly (hs : StrictLeading A ρ) (c : ℚ →+* V)
    (sp : Splits (coreMatrix A)) : ∃ P, Assembly (coreMatrix A) P := by
  obtain ⟨U,W,e,u,w,d⟩ := sp
  have r := hs.restrictions c
  obtain ⟨P,hP,cover,total,dis⟩ := flatten_split r.row r.col
    (decompose r.row r.col U) (decompose r.row r.col W) u w e d
  refine ⟨P,r,?_,cover,?_,dis⟩
  · intro H hH
    obtain ⟨a,b,t,z⟩ := hP H hH
    exact hs.piece c a t z b
  · rw [total,Fintype.card_coe]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 16)

end Sic4.SIC
