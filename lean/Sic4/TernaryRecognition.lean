import Sic4.TernaryOrbit

/-! A criterion on a single marked reduction, including all signs and
Frobenius conjugates. No phase or group action is assumed on the input. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail Walsh Matrix

variable {F : Type} [Field F] {A B : Matrix Label Label F}

theorem PathRigid.relabel (r : PathRigid A) (e : Equiv.Perm Label)
    (matchPaths : ∀ x z y, pathRatio B x z y = pathRatio A (e x) (e z) (e y)) :
    PathRigid B := by
  intro h skew p x z y
  let k (i j) := h (e.symm i) (e.symm j)
  have kp (a b) : ∑ u, pathRatio A a u b * (k a u + k u b - k a b) = 0 := by
    refine Eq.trans ?_ (p (e.symm a) (e.symm b))
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro u
    simp only [matchPaths,Equiv.apply_symm_apply,k]
  simpa only [k,Equiv.symm_apply_apply] using
    r k (fun _ _ => skew _ _) kp (e x) (e z) (e y)

def ReferenceChart (a : Label) (B : Matrix Label Label F) : Prop :=
  ∃ (t j : F) (e : Equiv.Perm Label), j^2 = -1 ∧ (t^2 - 2)^2 = -1 ∧
    ∀ x y, B x y = modelChart t j (e a) (e x) (e y)

theorem reference_ratio {a : Label} {t j : F} {e : Equiv.Perm Label}
    (nz : ∀ x y, modelGram t j x y ≠ 0)
    (eq : ∀ x y, B x y = modelChart t j (e a) (e x) (e y)) (x z y : Label) :
    pathRatio B x z y = pathRatio (modelGram t j) (e x) (e z) (e y) := by
  simp only [pathRatio,eq,modelChart,of_apply]
  field_simp [nz]

variable {V : ValuationSubring ℂ} [CharP (ResidueField V) 3] {a : Label}
    {R : Matrix Label Label (ResidueField V)} {S : SIC}

theorem reference_test (m : ReferenceChart a R) :
    PathRigid R ∧ ∃ σ : Equiv.Perm Label, PreservesPaths R σ ∧ σ ≠ 1 := by
  obtain ⟨t,j,e,hj,ht,eq⟩ := m
  obtain ⟨grid,rig,nz⟩ := all_reference_models V hj ht
  have p := reference_ratio nz eq
  refine ⟨rig.relabel e p,e⁻¹ * switch * e,?_,?_⟩
  · intro x z y
    simp only [p,Equiv.Perm.mul_apply,Equiv.Perm.apply_inv_self]
    exact grid.symmetric _ _ _
  · intro same
    have d := DFunLike.congr_fun same (e.symm 0)
    have h : switch 0 = 0 := by simpa using congrArg e d
    exact (by decide : (4 : Label) ≠ 0) h

theorem reference_of_standard (std : S.IsStandard)
    (red : ∀ i j, Reduces V (S.chartGram a i j) (R i j)) : ReferenceChart a R := by
  obtain ⟨e,he⟩ := std
  obtain ⟨t,j,hj,ht,_,charts⟩ := standard_three V
  refine ⟨t,j,e,hj,ht,fun x y => ?_⟩
  have eq := (S.equivalentVia_iff_triple standard e a).mp he x y
  simp only [chart_triple,Equiv.apply_eq_iff_eq] at eq
  have same := mul_right_cancel₀ (by split <;> norm_num) eq
  have r := red x y
  rw [same] at r
  exact r.unique (charts _ _ _)

/-- A single chart over one residue field suffices. No lift of a freely
chosen Galois conjugate of the model has to be physical. -/
theorem standard_iff_reference
    (red : ∀ i j, Reduces V (S.chartGram a i j) (R i j)) :
    S.IsStandard ↔ ReferenceChart a R := by
  refine ⟨fun h => reference_of_standard h red,fun m => ?_⟩
  obtain ⟨rig,σ,p,ne⟩ := reference_test m
  obtain ⟨_,_,_,w⟩ := physical_chart_three V S a
  have nz (i j) : R i j ≠ 0 := by
    rw [(red i j).unique (w i j).1]
    exact (w i j).2
  exact standard_of_rigid_symmetry red nz rig p ne

/-- Recognition without choosing a reference embedding. -/
theorem standard_iff_rigid_symmetry
    (red : ∀ i j, Reduces V (S.chartGram a i j) (R i j)) :
    S.IsStandard ↔ PathRigid R ∧
      ∃ σ : Equiv.Perm Label, PreservesPaths R σ ∧ σ ≠ 1 := by
  refine ⟨fun h => reference_test (reference_of_standard h red),?_⟩
  rintro ⟨rig,σ,p,ne⟩
  obtain ⟨_,_,_,w⟩ := physical_chart_three V S a
  have nz (i j) : R i j ≠ 0 := by
    rw [(red i j).unique (w i j).1]
    exact (w i j).2
  exact standard_of_rigid_symmetry red nz rig p ne

end Sic4.SIC
