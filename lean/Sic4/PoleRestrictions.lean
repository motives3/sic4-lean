import Sic4.PolePrincipal
import Sic4.PoleSink
import Sic4.PoleQuadrangle

/-! Local rank restrictions, valid in both orientations. Transposition
acts on the leading matrix, without changing the original valued field. -/
noncomputable section
namespace Sic4.PolePartition
open Matrix PoleCycles
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {A B C D H : Set ι}

theorem Moments.transposed (m : Moments N H) : Moments Nᵀ H := by
  constructor
  · intro i k
    simpa only [transpose_apply, mul_comm] using m.1 k i
  · intro i k r t
    simpa only [transpose_apply, mul_comm] using m.2 k i t r

theorem LocalMoments.transposed (m : LocalMoments N A B C) : LocalMoments Nᵀ C B A := by
  intro i hi k hk
  simpa only [transpose_apply, mul_comm] using m hk hi

omit [Fintype ι] in
theorem Rectangle.transposed (r : Rectangle N A B) : Rectangle Nᵀ B A := by
  refine ⟨?_,fun _ ha _ hb => r.2 hb ha⟩
  intro i hi j hj x hx y hy
  exact (r.1 hx hy hi hj).trans (mul_comm _ _)

omit [Fintype ι] in
theorem Independent.transposed (r : Independent N A) : Independent Nᵀ A :=
  fun _ ha _ hb => r hb ha

theorem FourBlocks.transposed (h : FourBlocks N A B C D) : FourBlocks Nᵀ A D C B := by
  obtain ⟨⟨a,b,c,d⟩,⟨ab,ac,ad,bc,bd,cd⟩,⟨ia,ib,ic,id⟩,⟨p,q,r,s⟩,⟨u,v,w,x⟩⟩ := h
  exact ⟨⟨a,d,c,b⟩,⟨ad,ac,ab,cd.symm,bd.symm,bc.symm⟩,
    ⟨ia.transposed,id.transposed,ic.transposed,ib.transposed⟩,
    ⟨s.transposed,r.transposed,q.transposed,p.transposed⟩,
    ⟨w.transposed,v.transposed,u.transposed,x.transposed⟩⟩

/-- Only residue-field statements are needed once the two obstructions
from the actual Gram have been established. -/
structure Restrictions (N : Matrix ι ι F) : Prop where
  rank : N.rank = 4
  oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0
  row : ∀ i, ∃ j, N i j ≠ 0
  col : ∀ j, ∃ i, N i j ≠ 0
  cycle : Quadrangle N
  moments : Moments N Set.univ
  exclude : ∀ {U W Z T : Set ι}, FourBlocks N U W Z T → False
  principal : ∀ {S : Set ι}, S.Nonempty →
    (∀ i ∈ S, ∃ j ∈ S, N i j ≠ 0) → (∀ j ∈ S, ∃ i ∈ S, N i j ≠ 0) →
    Moments (N.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) Set.univ →
    4 ≤ (N.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).rank

theorem Restrictions.transposed (h : Restrictions N) : Restrictions Nᵀ := by
  refine ⟨(rank_transpose N).trans h.rank,fun _ _ e => h.oriented e,h.col,h.row,?_,
    h.moments.transposed,?_,?_⟩
  · obtain ⟨x,y,z,t,a,b,c,d⟩ := h.cycle
    exact ⟨x,t,z,y,d,c,b,a⟩
  · intro U W Z T blocks
    exact h.exclude (by simpa only [transpose_transpose] using blocks.transposed :
      FourBlocks N U T Z W)
  · intro S hn row col m
    let P := N.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)
    change Moments Pᵀ Set.univ at m
    change 4 ≤ Pᵀ.rank
    rw [rank_transpose]
    exact h.principal hn col row (by simpa only [transpose_transpose] using m.transposed)

/-- Any nonempty part carrying both original moments whose rows have
rank at most three contains a sink in the induced directed graph. -/
theorem Restrictions.sink (h : Restrictions N) (hn : H.Nonempty)
    (m : Moments N H) (lo : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3) :
    ∃ i ∈ H, ∀ j ∈ H, N i j = 0 := by
  by_contra! hrow
  obtain ⟨S,hs,sub,row,col,m'⟩ := sink_core hn hrow m
  have bad := (h.principal hs row col m').trans ((restrict_rank sub).trans lo)
  exact (by decide : ¬4 ≤ 3) bad

theorem Restrictions.inner (h : Restrictions N) (m : Moments N H)
    (lo : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3) :
    (N.submatrix (Subtype.val : H → ι) (Subtype.val : H → ι)).rank ≤ 2 := by
  by_contra! high
  have hn : H.Nonempty := by
    by_contra he
    have empty : IsEmpty H := ⟨fun i => he ⟨i.val,i.property⟩⟩
    have ub := (N.submatrix (Subtype.val : H → ι) (Subtype.val : H → ι)).rank_le_card_width
    rw [Fintype.card_eq_zero] at ub
    omega
  obtain ⟨i,hi,z⟩ := h.sink hn m lo
  obtain ⟨j,hj,e⟩ := outgoing_of_saturated h.row (lo.trans high) i hi
  exact e (z j hj)

end Sic4.PolePartition
namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleCycles PolePartition
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

theorem StrictLeading.restrictions (hs : StrictLeading A ρ) (c : Ground V) :
    Restrictions (coreMatrix A) := by
  obtain ⟨_,row,col,ori,nil,pol,_⟩ := hs.active_core c
  exact ⟨hs.core_rank_four c,ori,row,col,hs.core_quadrangle c,
    moments_of_matrix nil pol,fun h => hs.no_four c h,fun hn => hs.principal_four c hn⟩

end Sic4.SIC
