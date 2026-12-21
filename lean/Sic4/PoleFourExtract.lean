import Sic4.PoleExtract
import Sic4.PoleRescaledCut

/-! Four consecutive full rectangles in one bounded realization.
The factors of a rectangle are used in both adjoining moment equations. -/

noncomputable section
namespace Sic4.SIC

open PoleReduction PoleScale PoleClass PolePartition FourierTail Matrix IsLocalRing
open scoped Classical

variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- Extract four disjoint classes and their cyclic connections in a single
diagonal gauge. All entries, including those outside the four rectangles,
remain integral after multiplication by the common scale. -/
theorem StrictLeading.four_parts (hs : StrictLeading A ρ)
    (c : Ground V) {U W Z T : Set (activeRows A)}
    (h : PolePartition.FourBlocks (coreMatrix A) U W Z T) :
    ∃ (B : Reciprocal K (1/5)) (δ : K) (_ : δ ≠ 0) (_ : Reduces V δ 0)
      (_ : ∀ i j, δ * B.gram i j ∈ V)
      (I J L M : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L) (_ : Fintype M)
      (P : Part B V δ I) (D : Part B V δ J) (E : Part B V δ L) (F : Part B V δ M),
      Connect P D ∧ Connect D E ∧ Connect E F ∧ Connect F P ∧
      (∀ i j, P.label i ≠ E.label j) ∧ (∀ i j, D.label i ≠ F.label j) := by
  letI := c.two
  letI := c.five
  obtain ⟨B,hB⟩ := regauge R A.weight A.nz
  have entry (i j : Label) : (A.entry i j : K) = (A.scale : K) * B.gram i j := by
    rw [hB]
    change (A.scale : K) * (A.weight i / A.weight j) * R.gram i j = _
    ring
  have bounded (i j : Label) : (A.scale : K) * B.gram i j ∈ V := by
    rw [← entry]
    exact (A.entry i j).property
  let N := coreMatrix A
  let labels (S : Set (activeRows A)) : S ↪ Label :=
    ⟨fun i => i.val.val, fun _ _ he => Subtype.ext (Subtype.ext he)⟩
  have red {S S' : Set (activeRows A)} (i : S) (j : S') :
      Reduces V ((A.scale : K) * B.gram (labels S i) (labels S' j)) (N i j) :=
    ⟨A.entry i.val.val j.val.val,entry _ _,rfl⟩
  have small {S : Set (activeRows A)} (ind : Independent N S) (i j : S) :
      Reduces V ((A.scale : K) * B.gram (labels S i) (labels S j)) 0 := by
    rw [← ind i.property j.property]
    exact red i j
  have across {S S' : Set (activeRows A)} {r : S → ResidueField V}
      {v : S' → ResidueField V}
      (fac : N.submatrix (Subtype.val : S → activeRows A) (Subtype.val : S' → activeRows A) =
        vecMulVec r v) (i : S) (j : S') :
      Reduces V ((A.scale : K) * B.gram (labels S i) (labels S' j)) (r i * v j) := by
    have eq : N i j = r i * v j := congrArg (fun M => M i j) fac
    rw [← eq]
    exact red i j
  have sep {S S' : Set (activeRows A)} (d : Disjoint S S') (i : S) (j : S') :
      labels S i ≠ labels S' j := by
    intro he
    have eq : i.val = j.val := Subtype.ext he
    exact Set.disjoint_left.mp d i.property (eq.symm ▸ j.property)
  obtain ⟨nu,nw,nz,nt⟩ := h.card_bounds
  rw [Set.toFinset_card] at nu nw nz nt
  obtain ⟨u,w,z,t⟩ := h.occupied
  obtain ⟨duw,duz,dut,dwz,dwt,dzt⟩ := h.separate
  obtain ⟨iu,iw,iz,it⟩ := h.independent
  obtain ⟨uw,wz,zt,tu⟩ := h.consecutive
  obtain ⟨ru,vw,nru,nvw,huw⟩ := uw.factorization u w
  obtain ⟨rw',vz,nrw,nvz,hwz⟩ := wz.factorization w z
  obtain ⟨rz,vt,nrz,nvt,hzt⟩ := zt.factorization z t
  obtain ⟨rt,vu,nrt,nvu,htu⟩ := tu.factorization t u
  obtain ⟨mw,mz,mt,mu⟩ := h.moments
  have hu := mu.factors t w nrt nvw htu huw
  have hw := mw.factors u z nru nvz huw hwz
  have hz := mz.factors w t nrw nvt hwz hzt
  have ht := mt.factors z u nrz nvu hzt htu
  let P : Part B V (A.scale : K) U :=
    ⟨labels U,ru,vu,nru,nvu,small iu,nu,hu.1,hu.2⟩
  let D : Part B V (A.scale : K) W :=
    ⟨labels W,rw',vw,nrw,nvw,small iw,nw,hw.1,hw.2⟩
  let E : Part B V (A.scale : K) Z :=
    ⟨labels Z,rz,vz,nrz,nvz,small iz,nz,hz.1,hz.2⟩
  let F : Part B V (A.scale : K) T :=
    ⟨labels T,rt,vt,nrt,nvt,small it,nt,ht.1,ht.2⟩
  exact ⟨B,A.scale,hs.nonzero,⟨A.scale,rfl,hs.vanishes⟩,bounded,
    U,W,Z,T,inferInstance,inferInstance,inferInstance,inferInstance,P,D,E,F,
    ⟨sep duw,across huw⟩,⟨sep dwz,across hwz⟩,
    ⟨sep dzt,across hzt⟩,⟨sep dut.symm,across htu⟩,sep duz,sep dwt⟩

end Sic4.SIC
