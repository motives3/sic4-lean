import Sic4.PoleTriangle
import Sic4.PoleTripartiteCut

/-! A rank-two minor from U to W determines the Fourier triple Z,
provided that W to Z and Z to U are full rank-one rectangles with
the two moments on Z. No covering hypothesis on the three classes. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale FourierTail PolePartition Matrix
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

theorem StrictLeading.opposite_class (hs : StrictLeading A ρ) (c : Ground V)
    {U W Z : Set (activeRows A)}
    (u : U.Nonempty) (w : W.Nonempty) (z : Z.Nonempty)
    (duw : Disjoint U W) (dwz : Disjoint W Z) (dzu : Disjoint Z U)
    (iw : Independent (coreMatrix A) W) (iz : Independent (coreMatrix A) Z)
    (wz : Rectangle (coreMatrix A) W Z) (zu : Rectangle (coreMatrix A) Z U)
    (uw : ¬Flat (coreMatrix A) U W)
    (mom : LocalMoments (coreMatrix A) W Z U) :
    ∃ (B : Reciprocal K (1/5)) (δ : K) (_ : δ ≠ 0) (C : Part B V δ Z)
      (_ : Good C) (a : U ↪ Label) (b : W ↪ Label),
      (∀ i j, a i ≠ b j) ∧ (∀ j k, b j ≠ C.label k) ∧ (∀ k i, C.label k ≠ a i) ∧
      (∀ i, ∃ v : ResidueField V, v ≠ 0 ∧
        ∀ k, Reduces V (δ * B.gram (C.label k) (a i)) (C.r k * v)) ∧
      (∀ j, ∃ r : ResidueField V, r ≠ 0 ∧
        ∀ k, Reduces V (δ * B.gram (b j) (C.label k)) (r * C.v k)) := by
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
  have nz := mom.middle_card wz zu w z u
  rw [Set.toFinset_card] at nz
  obtain ⟨rw',vz,nrw,nvz,hWZ⟩ := wz.factorization w z
  obtain ⟨rz,vu,nrz,nvu,hZU⟩ := zu.factorization z u
  have hz := mom.factors w u nrw nvu hWZ hZU
  let C : Part B V A.scale Z :=
    ⟨labels Z,rz,vz,nrz,nvz,small iz,nz,hz.1,hz.2⟩
  have fwd (i : U) : ∃ v : ResidueField V, v ≠ 0 ∧
      ∀ k, Reduces V ((A.scale : K) * B.gram (C.label k) (labels U i)) (C.r k * v) :=
    ⟨vu i,nvu i,fun k => across hZU k i⟩
  have back (j : W) : ∃ r : ResidueField V, r ≠ 0 ∧
      ∀ k, Reduces V ((A.scale : K) * B.gram (labels W j) (C.label k)) (r * C.v k) :=
    ⟨rw' j,nrw j,fun k => across hWZ j k⟩
  refine ⟨B,A.scale,hs.nonzero,C,?_,labels U,labels W,sep duw,sep dwz,sep dzu,fwd,back⟩
  unfold Flat at uw
  push_neg at uw
  obtain ⟨i,hi,j,hj,x,hx,y,hy,ne⟩ := uw
  let l : Fin 2 → U := ![⟨i,hi⟩,⟨j,hj⟩]
  let r : Fin 2 → W := ![⟨x,hx⟩,⟨y,hy⟩]
  let M := N.submatrix (fun k => (l k).val) (fun k => (r k).val)
  apply C.good_of_minor hs.nonzero ⟨A.scale,rfl,hs.vanishes⟩ (labels U) (labels W)
    (sep dwz) (sep dzu) bounded (small iw) fwd back l r M (fun s t => red (l s) (r t))
  rw [det_fin_two]
  exact sub_ne_zero.mpr ne

end Sic4.SIC
