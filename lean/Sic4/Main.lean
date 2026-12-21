import Sic4.AntiClassification
import Sic4.MarkedEnergy
import Sic4.MarkedValue
import Sic4.Trade

/-! Recognition of the standard configuration and consequences for a possible exception. -/

noncomputable section
namespace Sic4.SIC

theorem recognition (S : SIC) :
    (S.IsStandard ↔ S.WeylCovariant) ∧
    (S.IsStandard ↔ ∃ σ ∈ S.symmetryGroup, σ ≠ 1) ∧
    (S.IsStandard ↔ Nat.card S.symmetryGroup = 48) ∧
    (S.IsStandard ↔ S.RealQuartet) ∧
    (S.IsStandard ↔ ∃ U : Mat, ∃ σ : Equiv.Perm Label, S.AntiVia U σ) ∧
    (S.IsStandard ↔ MulAction.IsPretransitive S.symmetryGroup Label) ∧
    (∀ a, S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.defect σ a = 0) :=
  ⟨S.standard_iff_weyl, S.standard_iff_nontrivial, S.standard_iff_order,
    S.standard_iff_real, S.standard_iff_anti, S.standard_iff_transitive,
    S.standard_iff_defect⟩

theorem exceptional (S : SIC) (h : ¬ S.IsStandard) :
    Nat.card S.symmetryGroup = 1 ∧ ¬ S.RealQuartet ∧
    (∀ U σ, ¬ S.AntiVia U σ) ∧ ¬ S.WeylCovariant ∧
    (∀ a, ∀ σ : Equiv.Perm Label, σ ≠ 1 → S.defect σ a ≠ 0) := by
  refine ⟨S.symmetry_dichotomy.resolve_right (fun k => h k.1),
    mt S.standard_iff_real.mpr h, ?_, mt S.standard_iff_weyl.mpr h, ?_⟩
  · exact fun U σ k => h (S.standard_iff_anti.mpr ⟨U,σ,k⟩)
  · exact fun a σ hσ k => h ((S.standard_iff_defect a).mpr ⟨σ,hσ,k⟩)

theorem marked_obstruction (S : SIC) (a : Label)
    (h : S.J a ≠ -648 + 294 * Real.sqrt 5) :
    Nat.card S.symmetryGroup = 1 ∧ ¬ S.RealQuartet ∧ (∀ U σ, ¬ S.AntiVia U σ) := by
  have k := S.exceptional (fun e => h (e.J_value a))
  exact ⟨k.1,k.2.1,k.2.2.1⟩

/-- Two proposed universal statements, with neither assumed in the classification. -/
theorem uniqueness_iff_symmetry :
    (∀ S : SIC, S.IsStandard) ↔ (∀ S : SIC, ∃ σ ∈ S.symmetryGroup, σ ≠ 1) := by
  simp only [← standard_iff_nontrivial]

end Sic4.SIC
