import Sic4.TernaryPhysical
import Sic4.TernaryUniversal
import Mathlib.Algebra.Field.Subfield.Basic

/-! Uniform finite-field descent for physical arrays at three. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail Polynomial

/-- Fixed points of a positive Frobenius power form a finite subfield
even if the ambient field is infinite or imperfect. -/
theorem finite_fixed (F : Type) [Field F] [CharP F 3] {d : ℕ} (hd : 0 < d) :
    ∃ E : Subfield F, (E : Set F).Finite ∧
      ∀ x : F, x ∈ E ↔ x ^ (3 ^ d : ℕ) = x := by
  classical
  let E := (iterateFrobenius F 3 d).eqLocusField (RingHom.id F)
  refine ⟨E,?_,fun _ => Iff.rfl⟩
  let p := (X : F[X]) ^ (3 ^ d : ℕ) - X
  have pn : p ≠ 0 := by
    intro z
    have e := congrArg natDegree (sub_eq_zero.mp z)
    rw [natDegree_X_pow,natDegree_X] at e
    exact (one_lt_pow₀ (by decide : (1:ℕ) < 3) hd.ne').ne e.symm
  apply (Finset.finite_toSet p.roots.toFinset).subset
  intro x hx
  have h : x ^ (3 ^ d : ℕ) = x := hx
  change x ∈ p.roots.toFinset
  rw [Multiset.mem_toFinset,mem_roots pn]
  simp [IsRoot,p,h]

private theorem root_fixed {F : Type} [Field F] [CharP F 3] {j : F} (hj : j^2 = -1)
    (n : ℕ) : j ^ (3 ^ (n+n) : ℕ) = j := by
  let f := iterateFrobenius F 3 n
  have eq : f j ^ 2 = j ^ 2 := by rw [← map_pow,hj,map_neg,map_one]
  rw [← iterateFrobenius_def,iterateFrobenius_add_apply]
  change f (f j) = j
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

/-- The exponent is chosen before the valuation. For each place one
subfield and one choice of the square root work at once, for all SICs,
all marks and every entry of all three matrices. -/
theorem finite_field_descent :
    ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring ℂ) [CharP (ResidueField V) 3],
      ∃ (E : Subfield (ResidueField V)) (j : ResidueField V), (E : Set (ResidueField V)).Finite ∧
        (∀ x : ResidueField V, x ∈ E ↔ x ^ (3 ^ d : ℕ) = x) ∧
        j ∈ E ∧ Reduces V (Real.sqrt 5 : ℂ) j ∧ j^2 = -1 ∧
        ∀ (S : SIC) (a : Label), ∃ G T U, TernaryForm V j S a G T U ∧
          ∀ i k, G i k ∈ E ∧ T i k ∈ E ∧ U i k ∈ E := by
  obtain ⟨n,hn,fix⟩ := uniform_period
  have pos : 0 < n+n := by omega
  refine ⟨n+n,pos,?_⟩
  intro V h3
  obtain ⟨E,fin,mem⟩ := finite_fixed (ResidueField V) pos
  obtain ⟨j,red,root,all⟩ := physical_three V
  have inE : j ∈ E := (mem j).mpr (root_fixed root n)
  refine ⟨E,j,fin,mem,inE,red,root,?_⟩
  intro S a
  obtain ⟨G,T,U,h⟩ := all S a
  have g (i k) : G i k ∈ E := by
    have e := fix _ a G h.chart i k
    rw [mem,pow_add, pow_mul,e,e]
  have t (i k) : T i k ∈ E := by
    rw [h.scale]
    exact E.mul_mem inE (g i k)
  have w (i) : anchorScale j a i ∈ E := by
    unfold anchorScale
    split
    · exact E.one_mem
    · exact inE
  refine ⟨G,T,U,h,fun i k => ⟨g i k,t i k,?_⟩⟩
  rw [h.gauge]
  exact E.div_mem (E.mul_mem (w i) (t i k)) (w k)

end Sic4.SIC
