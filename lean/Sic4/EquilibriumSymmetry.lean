import Sic4.EquilibriumRecovery
import Sic4.OrientedField

/-! A permutation of the labels preserves the linear equilibrium conditions
exactly when it comes from a unitary or an antiunitary. -/

noncomputable section
namespace Sic4
open Matrix Finset

namespace Reciprocal
variable {K : Type*} [Field K] {c : K} (R : Reciprocal K c)

theorem balanced_of_cartan (h : Label → Label → K)
    (hs : ∀ i j, h i j = h j i) (hd : ∀ i, h i i = 0)
    (hv : ∀ i j, (∑ k, h i k * R.cartan i j k) = 0) : R.equilibrium h := by
  refine ⟨hs,hd,fun i => ?_⟩
  let A := ∑ k, h i k • R.P k
  let X := R.P i * A - A * R.P i
  have t : X.trace = 0 := by unfold X; rw [trace_sub,trace_mul_comm,sub_self]
  have z (j : Label) : (X * R.P j).trace = 0 := by
    have e : (∑ k, h i k * R.cartan i k j) = 0 := by
      simp only [R.cartan_swap i _ j, mul_neg,sum_neg_distrib,hv i j,neg_zero]
    simp only [R.cartan_trace,Matrix.sub_mul,trace_sub,mul_sub,sum_sub_distrib] at e
    simpa only [X,A, Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,
      Matrix.sub_mul,trace_sub,trace_sum,trace_smul,smul_eq_mul] using e
  have e := R.scaled_coordinates X
  simp only [z,t,mul_zero,sub_zero,zero_smul,sum_const_zero] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr (Ne.symm R.ne)))

theorem gauge_triangle {a b : Label → Label → K} (h : gaugeRelated a b) (i j l : Label) :
    a i j * a j l * a l i = b i j * b j l * b l i := by
  obtain ⟨z,hz,hg⟩ := h
  rw [hg,hg,hg,div_mul_div_comm,div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero (hz _) (hz _)) (hz _))]
  ring

end Reciprocal

namespace SIC
variable (S : SIC)

/-- We reorder the underlying labels, keeping the coefficients of the
tested symmetric array fixed. -/
def reordered (σ : Equiv.Perm Label) : Reciprocal ℂ (1/5) where
  u i := S.reciprocal.u (σ i)
  v i := S.reciprocal.v (σ i)
  unit i := S.reciprocal.unit (σ i)
  angle i j hij := S.reciprocal.angle (σ i) (σ j) (σ.injective.ne hij)
  ne := S.reciprocal.ne

def preservesEquilibria (σ : Equiv.Perm Label) : Prop :=
  ∀ h, S.reciprocal.equilibrium h → (S.reordered σ).equilibrium h

theorem preserves_iff_extended (σ : Equiv.Perm Label) :
    S.preservesEquilibria σ ↔ S.extendedPerm σ := by
  constructor
  · intro h
    rcases S.reciprocal.equilibrium_recovery (S.reordered σ) h with h|h
    · left
      apply (S.mem_symmetryGroup_iff_triple σ 0).mpr
      exact fun i j => Reciprocal.gauge_triangle h 0 i j
    · right
      apply (S.anti_iff_triple σ 0).mpr
      intro i j
      rw [S.triple_reverse]
      have e := Reciprocal.gauge_triangle h 0 j i
      change S.triple 0 j i = overlap (S.v (σ j)) (S.v (σ 0)) *
        overlap (S.v (σ i)) (S.v (σ j)) * overlap (S.v (σ 0)) (S.v (σ i)) at e
      rw [e,triple]
      ring
  · intro h g hg
    apply (S.reordered σ).balanced_of_cartan g hg.1 hg.2.1
    intro i j
    have t := S.reciprocal.cartan_balanced g hg i j
    rcases h with hu|⟨U,hu⟩
    · have eq (k : Label) : (S.reordered σ).cartan i j k = S.reciprocal.cartan i j k := by
        change S.triple (σ i) (σ j) (σ k) - S.triple (σ i) (σ k) (σ j) =
          S.triple i j k - S.triple i k j
        rw [(S.mem_symmetryGroup_iff_triple σ i).mp hu j k,
          (S.mem_symmetryGroup_iff_triple σ i).mp hu k j]
      simpa only [eq] using t
    · have eq (k : Label) : (S.reordered σ).cartan i j k = -S.reciprocal.cartan i j k := by
        change S.triple (σ i) (σ j) (σ k) - S.triple (σ i) (σ k) (σ j) =
          -(S.triple i j k - S.triple i k j)
        rw [← hu.triples,← hu.triples,S.triple_reverse,S.triple_reverse,neg_sub]
      simp only [eq,mul_neg,sum_neg_distrib,t,neg_zero]

theorem standard_iff_equilibrium :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesEquilibria σ := by
  constructor
  · intro e
    obtain ⟨σ,h,hn⟩ := S.standard_iff_nontrivial.mp e
    exact ⟨σ,hn,(S.preserves_iff_extended σ).mpr (Or.inl h)⟩
  · rintro ⟨σ,hn,h⟩
    rcases (S.preserves_iff_extended σ).mp h with u|⟨U,d⟩
    · exact S.standard_of_symmetry σ u hn
    · exact d.standard

end SIC
end Sic4
