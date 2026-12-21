import Sic4.SquareModel
import Sic4.FlipMate

/-! Reconstruction of an independent realization of the reference
square data. Labels remain fixed in the conclusion. -/

namespace Sic4.SIC
open Walsh

variable (S T : SIC)

/-- With either input in the reference orbit, no second labelled
unitary class realizes the same marked squares. -/
theorem labelled_standard_squares (std : S.IsStandard) (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 := by
  obtain ⟨τ,ht⟩ := S.standard_of_squares T a power std
  obtain ⟨σ,hs⟩ := std
  have s (i j k : Label) : S.triple i j k = standard.triple (σ i) (σ j) (σ k) :=
    (S.equivalentVia_iff_triple standard σ i).mp hs j k
  have t (i j k : Label) : T.triple i j k = standard.triple (τ i) (τ j) (τ k) :=
    (T.equivalentVia_iff_triple standard τ i).mp ht j k
  have h : SquareAction (τ * σ⁻¹) := by
    intro i j k
    have e := S.squares_from_mark T a power (σ.symm i) (σ.symm j) (σ.symm k)
    simpa only [s,t,Equiv.apply_symm_apply,Equiv.Perm.mul_apply] using e
  apply (S.equivalentVia_iff_triple T 1 a).mpr
  intro i j
  have e := (standard.mem_symmetryGroup_iff_triple _ (σ a)).mp h.mem (σ i) (σ j)
  simpa only [Equiv.Perm.mul_apply,Equiv.Perm.inv_apply_self,
    Equiv.Perm.one_apply,s,t] using e

end Sic4.SIC
