import Sic4.AnchorDiagram

/-! Reduction to seventy columns of the explicit reference. -/
noncomputable section
namespace Sic4.Anchor
open Finset Link

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

section Transport
variable (S : SIC) (σ : Equiv.Perm Label) (f : ℂ →+* ℂ)
  (t : ∀ i j k, f (phase S i j k) = phase S (σ i) (σ j) (σ k))
  (real : f (Real.sqrt 5 : ℂ) = Real.sqrt 5)

include t real

theorem bond_map (a i j : Label) :
    f (bond S a i j) = bond S (σ a) (σ i) (σ j) := by
  by_cases ai : a = i
  · subst i
    by_cases aj : a = j
    · subst j
      simp only [bond, gauge, if_true, star_one, mul_one, one_mul, edge, Flow.diag, real]
    · rw [bond_from S aj, map_one, bond_from S (σ.injective.ne aj)]
  by_cases aj : a = j
  · subst j
    rw [bond_to S ai, map_one, bond_to S (σ.injective.ne ai)]
  rw [bond_off S ai aj, t, bond_off S (σ.injective.ne ai) (σ.injective.ne aj)]

theorem directed_map (a i j : Label) (n : ℤ) :
    f (directed S a i j n) = directed S (σ a) (σ i) (σ j) n := by
  unfold directed
  split <;> rw [map_pow, bond_map S σ f t real]

theorem Spoke.val_map (u : Spoke) (p : Triple) (i : Label) :
    f (u.val S p i) = u.val S (p.act σ) (σ i) := by
  simp only [val, map_mul, directed_map S σ f t real, Triple.act]

theorem Filling.val_map (d : Filling) (p : Triple) :
    f (d.val S p) = d.val S (p.act σ) := by
  cases d with
  | empty => exact map_one _
  | single u =>
    rw [val, val, map_sum]
    exact Fintype.sum_equiv σ _ _ fun i => Spoke.val_map S σ f t real u p i
  | pair u v n =>
    simp only [val, map_sum]
    refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
    rw [map_mul, map_mul, map_pow, Spoke.val_map S σ f t real,
      Spoke.val_map S σ f t real, bond_map S σ f t real]
    rfl

theorem Diagram.val_map (d : Diagram) (p : Triple) :
    f (d.val S p) = d.val S (p.act σ) := by
  rw [val, val, map_mul, map_zpow₀, Filling.val_map S σ f t real, tau, t]
  rfl
end Transport

theorem Diagram.on_orbit (d : Diagram) (p : Triple) (σ : Equiv.Perm Label)
    (h : σ ∈ standard.symmetryGroup) :
    d.val standard p = d.val standard (p.act σ) := by
  refine val_map standard σ (RingHom.id ℂ) ?_ rfl d p
  intro i j k
  exact congrArg (fun z : ℂ => 5 * (Real.sqrt 5 : ℂ) * z)
    ((standard.mem_symmetryGroup_iff_triple σ i).mp h j k)

theorem Diagram.reflection (d : Diagram) (p : Triple) :
    star (d.val standard p) = d.val standard (p.act Walsh.reflection) := by
  have anti : standard.AntiVia (1 : Mat) Walsh.reflection := by
    refine ⟨by simp, fun i => ?_⟩
    rw [Matrix.one_mulVec]
    exact Walsh.reflection_action i
  refine val_map standard Walsh.reflection (starRingEnd ℂ) ?_ ?_ d p
  · intro i j k
    change star (5 * (Real.sqrt 5 : ℂ) * standard.triple i j k) =
      5 * (Real.sqrt 5 : ℂ) * standard.triple _ _ _
    rw [star_mul, anti.triples, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_ofReal, mul_comm (Real.sqrt 5 : ℂ), mul_comm]
  · exact Complex.conj_ofReal _

abbrev Rows (n : ℕ) := Fin n → Diagram

def values {n : ℕ} (d : Rows n) (S : SIC) : Matrix (Fin n) Samples ℂ :=
  Matrix.of fun i p => (d i).val S (sample p)

def basisValues {n : ℕ} (d : Rows n) : Matrix (Fin n) BasisLabels ℂ :=
  (values d standard).submatrix id orbitSamples

theorem on_representatives {n : ℕ} (d : Rows n) (p : Triple) :
    ∃ j : BasisLabels, ∀ i, (d i).val standard p = basisValues d i j := by
  obtain ⟨j,σ,h,rfl⟩ := orbit_cover p
  exact ⟨j, fun i => ((d i).on_orbit (orbitReps j) σ h).symm⟩

theorem covered {n : ℕ} (d : Rows n) :
    covers (basisValues d) (values d standard) := by
  intro p
  obtain ⟨j,h⟩ := on_representatives d (sample p)
  exact ⟨j,1,fun i => (h i).trans (one_mul _).symm⟩

theorem conjugates_covered {n : ℕ} (d : Rows n) :
    ∀ p, ∃ j : BasisLabels, ∃ z : ℂ, ∀ i,
      star (values d standard i p) = z * basisValues d i j := by
  intro p
  obtain ⟨j,h⟩ := on_representatives d ((sample p).act Walsh.reflection)
  exact ⟨j,1,fun i => ((d i).reflection (sample p)).trans ((h i).trans (one_mul _).symm)⟩

def swapSamples : Equiv.Perm Samples :=
  sampleEquiv.trans ((show Equiv.Perm Triple from
    ⟨Triple.swap, Triple.swap, fun _ => rfl, fun _ => rfl⟩).trans sampleEquiv.symm)

theorem sample_swap (p : Samples) : sample (swapSamples p) = (sample p).swap :=
  sampleEquiv.apply_symm_apply _

theorem swap_gram {n : ℕ} (d : Rows n) (S : SIC) :
    realGram (values (Diagram.swap ∘ d) S) = realGram (values d S) := by
  funext i j
  refine Fintype.sum_equiv swapSamples _ _ fun p => ?_
  simp only [values, Matrix.of_apply, Function.comp_apply, sample_swap, Diagram.val_swap]

end Sic4.Anchor
