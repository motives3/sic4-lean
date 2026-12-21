import Sic4.Classification
import Sic4.RealTriples

/-! Equivalent recognition tests. The real-triple test does not depend on
the arbitrary phases used in choosing the sixteen input vectors. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

def RealQuartet (S : SIC) : Prop :=
  ∃ b : Fin 4 → Label, Function.Injective b ∧
    ∀ i j, (S.triple (b 0) (b i) (b j)).im = 0

theorem standard_iff_real (S : SIC) : S.IsStandard ↔ S.RealQuartet := by
  constructor
  · intro h
    obtain ⟨T,eq,b,hb,hg⟩ := S.positive_of_transitive h.weyl.transitive
    refine ⟨b,hb,(S.real_triples_iff b hb).mpr ⟨T,eq,?_⟩⟩
    intro i j hij
    have q : (Real.sqrt 5 : ℂ)^2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
    rw [hg i j hij, div_pow, q]
    norm_num
  · rintro ⟨b,hb,h⟩
    obtain ⟨T,e,k⟩ := (S.real_triples_iff b hb).mp h
    obtain ⟨_,f⟩ := T.standard_of_real b hb k
    exact ⟨_,e.trans f⟩

theorem standard_iff_defect (S : SIC) (a : Label) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.defect σ a = 0 := by
  rw [standard_iff_nontrivial]
  simp only [defect_eq_zero_iff, and_comm]

theorem standard_iff_transitive (S : SIC) :
    S.IsStandard ↔ MulAction.IsPretransitive S.symmetryGroup Label := by
  refine ⟨fun h => h.weyl.transitive, fun h => ?_⟩
  obtain ⟨T,e,k⟩ := S.positive_of_transitive h
  obtain ⟨_,f⟩ := k.standard
  exact ⟨_,e.trans f⟩

theorem projective_symmetry (S : SIC) (U : Mat) (σ : Equiv.Perm Label)
    (hu : Uᴴ * U = 1) (act : S.PermutesRays U σ)
    (hn : ∀ c : ℂ, U ≠ c • (1 : Mat)) : S.IsStandard := by
  apply S.standard_of_symmetry σ ⟨U,hu,act⟩
  intro he
  have comm (i : Label) : U * S.P i = S.P (σ i) * U := by
    rw [← S.projector_action act i, Matrix.mul_assoc, hu, mul_one]
  obtain ⟨c,hc⟩ := S.scalar_of_fixes_all comm (by rw [he]; intro; rfl)
  exact hn c hc

/-- Reformulation of the open universal question. -/
theorem automatic_covariance_iff :
    (∀ S : SIC, S.WeylCovariant) ↔ (∀ S : SIC, S.RealQuartet) := by
  simp only [← standard_iff_weyl, ← standard_iff_real]

end Sic4.SIC
