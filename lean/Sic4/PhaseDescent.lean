import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! Descent of algebraic phase data under abstract field embeddings of ℂ. -/

namespace Sic4.SIC

/-- Extend a field automorphism by fixing a transcendence basis, then passing
to the algebraic closure of the resulting polynomial ring. -/
private theorem extend_to_complex (K : Type*) [Field K] [Algebra K ℂ] (τ : K ≃+* K) :
    ∃ σ : ℂ →+* ℂ, ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ (τ x) := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K ℂ
  let A := Algebra.adjoin K (Set.range v)
  let e : MvPolynomial ι K ≃ₐ[K] A := hv.1.aevalEquiv
  let g : A ≃+* A :=
    (e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv ι τ)).trans e.toRingEquiv
  have hg (x : K) : g (algebraMap K A x) = algebraMap K A (τ x) := by
    change e (MvPolynomial.map τ.toRingHom (e.symm (algebraMap K A x))) = _
    rw [e.symm.commutes]
    change e (MvPolynomial.map τ.toRingHom (MvPolynomial.C x)) = _
    rw [MvPolynomial.map_C]
    exact e.commutes (τ x)
  letI : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  refine ⟨(IsAlgClosure.equivOfEquiv ℂ ℂ g).toRingHom, fun x ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply K A ℂ x,
    IsScalarTower.algebraMap_apply K A ℂ (τ x), ← hg]
  exact IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ g _

/-- An algebraic number over a complex subfield belongs to that subfield if
every complex field embedding fixing the subfield fixes the number. -/
theorem complex_descent (F : Subfield ℂ) (z : ℂ) (alg : IsAlgebraic F z)
    (fix : ∀ σ : ℂ →+* ℂ, (∀ x ∈ F, σ x = x) → σ z = z) : z ∈ F := by
  let K := algebraicClosure F ℂ
  let y : K := ⟨z, mem_algebraicClosure_iff.mpr alg⟩
  have hy : y ∈ (⊥ : IntermediateField F K) := by
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    intro τ _
    obtain ⟨σ, hσ⟩ := extend_to_complex K τ.toRingEquiv
    have hF (x : ℂ) (hx : x ∈ F) : σ x = x := by
      have h := hσ (algebraMap F K ⟨x, hx⟩)
      rw [AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, τ.commutes] at h
      exact h
    apply (algebraMap K ℂ).injective
    exact (hσ y).symm.trans (fix σ hF)
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hy
  exact (show (x : ℂ) = z from congrArg (algebraMap K ℂ) hx) ▸ x.property

end Sic4.SIC
