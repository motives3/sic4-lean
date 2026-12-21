import Sic4.PoleClass
import Sic4.PoleThreeBlocks

/-!
Extracting all three endpoint profiles simultaneously from the active
rank-three branch. One factorization is used for each rectangle, both
when computing moments and when specifying connections.
-/

noncomputable section

namespace Sic4.PolePartition
open Matrix Finset
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {A B C : Set ι}

/-- The two-step weights along a pair of full rectangles differ from the
product of the two middle factors by one nonzero scalar. The same choice
of factors therefore gives both vanishing moments. -/
theorem LocalMoments.factors (m : LocalMoments N A B C)
    (a : A.Nonempty) (c : C.Nonempty)
    {rA : A → F} {vB rB : B → F} {vC : C → F}
    (nr : ∀ i, rA i ≠ 0) (nv : ∀ k, vC k ≠ 0)
    (ab : N.submatrix (Subtype.val : A → ι) (Subtype.val : B → ι) = vecMulVec rA vB)
    (bc : N.submatrix (Subtype.val : B → ι) (Subtype.val : C → ι) = vecMulVec rB vC) :
    (∑ j, rB j * vB j) = 0 ∧ (∑ j, (rB j * vB j)^2) = 0 := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨k,hk⟩ := c
  let d := rA ⟨i,hi⟩ * vC ⟨k,hk⟩
  have hd : d ≠ 0 := mul_ne_zero (nr _) (nv _)
  have he (j : B) : N i j * N j k = d * (rB j * vB j) := by
    have e₁ : N i j = rA ⟨i,hi⟩ * vB j :=
      congrArg (fun M => M ⟨i,hi⟩ j) ab
    have e₂ : N j k = rB j * vC ⟨k,hk⟩ :=
      congrArg (fun M => M j ⟨k,hk⟩) bc
    dsimp only [d]
    rw [e₁,e₂]
    ring
  obtain ⟨h₁,h₂⟩ := m hi hk
  have index (f : ι → F) : (∑ j ∈ B.toFinset, f j) = ∑ j : B, f j :=
    Finset.sum_subtype B.toFinset (fun _ => Set.mem_toFinset) f
  rw [index] at h₁ h₂
  simp only [he, mul_pow, ← Finset.mul_sum] at h₁ h₂
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hd,
    by simpa only [mul_pow] using (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hd)⟩

end Sic4.PolePartition

namespace Sic4.PoleClass
open IsLocalRing FourierTail PolePartition Matrix
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} {N : Matrix ι ι (ResidueField V)}

private def restrictLabels (f : ι ↪ Label) (U : Set ι) : U ↪ Label :=
  ⟨fun i => f i, fun _ _ he => Subtype.ext (f.injective he)⟩

omit [Fintype ι] in
private theorem internal {U : Set ι} (f : ι ↪ Label)
    (red : ∀ i j, Reduces V (δ * R.gram (f i) (f j)) (N i j)) (self : Independent N U) :
    ∀ i j : U, Reduces V (δ * R.gram (restrictLabels f U i) (restrictLabels f U j)) 0 := by
  intro i j
  rw [← self i.property j.property]
  exact red i j

omit [Fintype ι] in
private theorem across {U W : Set ι} (f : ι ↪ Label)
    (red : ∀ i j, Reduces V (δ * R.gram (f i) (f j)) (N i j))
    {r : U → ResidueField V} {v : W → ResidueField V}
    (rect : N.submatrix (Subtype.val : U → ι) (Subtype.val : W → ι) = vecMulVec r v) :
    ∀ (i : U) (j : W), Reduces V
      (δ * R.gram (restrictLabels f U i) (restrictLabels f W j)) (r i * v j) := by
  intro i j
  have e : N i j = r i * v j := congrArg (fun M => M i j) rect
  rw [← e]
  exact red i j

omit [Fintype ι] in
private theorem separate {U W : Set ι} (f : ι ↪ Label) (d : Disjoint U W) :
    ∀ (i : U) (j : W), restrictLabels f U i ≠ restrictLabels f W j := by
  intro i j eq
  have he : i.val = j.val := f.injective eq
  exact Set.disjoint_left.mp d i.property (he.symm ▸ j.property)

/-- A bounded realization of the three support blocks supplies compatible
parts on their actual index sets. -/
theorem extract {U W Z : Set ι} (f : ι ↪ Label)
    (red : ∀ i j, Reduces V (δ * R.gram (f i) (f j)) (N i j))
    (h : ThreeBlocks N U W Z)
    (nu : 3 ≤ U.toFinset.card) (nw : 3 ≤ W.toFinset.card) (nz : 3 ≤ Z.toFinset.card) :
    ∃ (A : Part R V δ U) (D : Part R V δ W) (E : Part R V δ Z),
      Connect A D ∧ Connect D E ∧ Connect E A := by
  obtain ⟨a,b,c⟩ := h.occupied
  obtain ⟨dab,dac,dbc⟩ := h.separate
  obtain ⟨ia,ib,ic⟩ := h.independent
  obtain ⟨ab,bc,ca⟩ := h.consecutive
  obtain ⟨rA,vD,nrA,nvD,hAD⟩ := ab.factorization a b
  obtain ⟨rD,vE,nrD,nvE,hDE⟩ := bc.factorization b c
  obtain ⟨rE,vA,nrE,nvA,hEA⟩ := ca.factorization c a
  obtain ⟨mD,mE,mA⟩ := h.moments
  have hA := mA.factors c b nrE nvD hEA hAD
  have hD := mD.factors a c nrA nvE hAD hDE
  have hE := mE.factors b a nrD nvA hDE hEA
  rw [Set.toFinset_card] at nu nw nz
  let A : Part R V δ U :=
    ⟨restrictLabels f U,rA,vA,nrA,nvA,internal f red ia,nu,hA.1,hA.2⟩
  let D : Part R V δ W :=
    ⟨restrictLabels f W,rD,vD,nrD,nvD,internal f red ib,nw,hD.1,hD.2⟩
  let E : Part R V δ Z :=
    ⟨restrictLabels f Z,rE,vE,nrE,nvE,internal f red ic,nz,hE.1,hE.2⟩
  exact ⟨A,D,E,⟨separate f dab,across f red hAD⟩,
    ⟨separate f dbc,across f red hDE⟩,⟨separate f dac.symm,across f red hEA⟩⟩

end Sic4.PoleClass


namespace Sic4.SIC
open PoleReduction PoleScale PoleClass FourierTail
open scoped Classical

variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- The rank-three case of a strict leading matrix gives one common
field-level system, one common scale reducing to zero and three compatible
parts with both moments. No choice of a second gauge is made at a join. -/
theorem StrictLeading.extract_parts (hs : StrictLeading A ρ)
    (c : Ground V) (rk : (coreMatrix A).rank ≤ 3) :
    ∃ (B : Reciprocal K (1/5)) (δ : K) (_ : δ ≠ 0) (_ : Reduces V δ 0)
      (I J L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L)
      (P : Part B V δ I) (D : Part B V δ J) (E : Part B V δ L),
      Connect P D ∧ Connect D E ∧ Connect E P := by
  obtain ⟨U,W,Z,h,nu,nw,nz⟩ := hs.rank_three_blocks c rk
  obtain ⟨B,hB⟩ := regauge R A.weight A.nz
  let f : activeRows A ↪ Label := ⟨Subtype.val, fun _ _ he => Subtype.ext he⟩
  have red (i j : activeRows A) :
      Reduces V ((A.scale : K) * B.gram (f i) (f j)) (coreMatrix A i j) := by
    refine ⟨A.entry (f i) (f j), ?_, rfl⟩
    rw [hB]
    change (A.scale : K) * (A.weight (f i) / A.weight (f j)) * R.gram (f i) (f j) = _
    ring
  obtain ⟨P,D,E,join⟩ := PoleClass.extract f red h nu nw nz
  exact ⟨B,A.scale,hs.nonzero,⟨A.scale,rfl,hs.vanishes⟩,
    U,W,Z,inferInstance,inferInstance,inferInstance,P,D,E,join⟩

end Sic4.SIC
