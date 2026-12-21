import Sic4.PoleOppositeClass
import Sic4.PoleTripartiteSize
import Sic4.PoleTripartition
import Sic4.PoleBothModes

/-! A rank-two minor, two complete rectangles and the localized moments
are incompatible with a pole. Thus a triangle and quadrangle coexist. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleCycles PolePartition
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- A local obstruction. The classes need not cover the active matrix.
The rectangle returning from U to W may have missing entries. -/
theorem StrictLeading.no_tripartite_minor (hs : StrictLeading A ρ) (c : Ground V)
    {U W Z : Set (activeRows A)}
    (u : U.Nonempty) (w : W.Nonempty) (z : Z.Nonempty)
    (duw : Disjoint U W) (dwz : Disjoint W Z) (dzu : Disjoint Z U)
    (iw : Independent (coreMatrix A) W) (iz : Independent (coreMatrix A) Z)
    (wz : Rectangle (coreMatrix A) W Z) (zu : Rectangle (coreMatrix A) Z U)
    (uw : ¬Flat (coreMatrix A) U W)
    (uvw : Localizes (coreMatrix A) Set.univ U W Z)
    (wzu : Localizes (coreMatrix A) Set.univ W Z U)
    (zuw : Localizes (coreMatrix A) Set.univ Z U W) : False := by
  letI := c.two
  letI := c.five
  obtain ⟨_,_,_,_,nil,pol,_⟩ := hs.active_core c
  have m := moments_of_matrix nil pol
  obtain ⟨hu,hw⟩ := tripartite_size m z wz zu uw uvw zuw
  obtain ⟨B,δ,nd,C,hc,a,b,ab,bc,ca,outgoing,incoming⟩ :=
    hs.opposite_class c u w z duw dwz dzu iw iz wz zu uw (wzu.transfer m)
  have bd := hc.neighbor_bound c nd a b ab bc ca outgoing incoming
  omega

theorem StrictLeading.core_quadrangle (hs : StrictLeading A ρ) (c : Ground V) :
    Quadrangle (coreMatrix A) := by
  obtain ⟨_,row,col,ori,_⟩ := hs.active_core c
  by_contra nq
  obtain ⟨U,W,Z,u,w,z,duw,dwz,dzu,_,iw,iz,wz,zu,uw,uvw,wzu,zuw⟩ :=
    tripartite_of_no_quad ori row col (hs.core_rank_four c) (hs.core_triangle c) nq
  exact hs.no_tripartite_minor c u w z duw dwz dzu iw iz wz zu uw uvw wzu zuw

theorem StrictLeading.quadrangle (hs : StrictLeading A ρ) (c : Ground V) :
    Quadrangle A.leading := by
  obtain ⟨i,j,k,l,h₁,h₂,h₃,h₄⟩ := hs.core_quadrangle c
  exact ⟨i.val,j.val,k.val,l.val,h₁,h₂,h₃,h₄⟩

/-- The two-component reduction no longer needs a quadrangle hypothesis. -/
theorem StrictLeading.no_split (hs : StrictLeading A ρ) (c : Ground V)
    {H : Set (activeRows A)}
    (shared : ((coreMatrix A).submatrix (Subtype.val : ↥(Hᶜ : Set (activeRows A)) → activeRows A) id).rank ≤ 1)
    (inner : ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) (Subtype.val : H → activeRows A)).rank ≤ 2)
    (outer : ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank ≤ 3)
    (hH : Moments (coreMatrix A) H) (hK : Moments (coreMatrix A) Hᶜ) : False :=
  hs.no_two_component c shared inner outer (hs.core_quadrangle c) hH hK

/-- Both cycles occur in one and the same realization. -/
theorem cycles_of_infinite {a : Label} (hi : (shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : Gauge R V) (ρ : LogGroup V),
      (∀ i, R.gram a i = 1) ∧ StrictLeading A ρ ∧ A.leading.rank = 4 ∧
      (coreMatrix A).rank = 4 ∧ Triangle (coreMatrix A) ∧ Quadrangle (coreMatrix A) := by
  obtain ⟨F,hF,hcl,W,c,B,T,d,hb,hs,hr,hc,tri⟩ := triangle_of_infinite hi
  exact ⟨F,hF,hcl,W,c,B,T,d,hb,hs,hr,hc,tri,hs.core_quadrangle c⟩

end Sic4.SIC
