import Sic4.Recognition
import Sic4.AntiAction
import Sic4.AntiTrace
import Sic4.ExampleAnti

/-! Antiunitary recognition, including the case where the square fixes every ray. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable {S : SIC} {U : Mat} {σ : Equiv.Perm Label}

theorem AntiVia.fixed_square (d : S.AntiVia U σ) :
    (fixed σ).card^2 = (fixed (σ*σ)).card := by
  have tr := S.anti_trace U Uᴴ σ (Matrix.mul_eq_one_comm.mp d.1) d.projector
  obtain ⟨hu,ha⟩ := d.square
  have he := S.fixed_normSq _ _ (Matrix.mul_eq_one_comm.mp hu) (S.projector_action ha)
  rw [← tr, Complex.normSq_natCast] at he
  rw [sq]
  exact_mod_cast he.symm

theorem AntiVia.four (d : S.AntiVia U σ) (he : σ*σ=1) :
    (fixed σ).card = 4 := by
  have h := d.fixed_square
  have hi : fixed (1 : Equiv.Perm Label) = Finset.univ := by ext; simp [fixed]
  rw [he,hi,Finset.card_univ,Fintype.card_fin] at h
  nlinarith

theorem AntiVia.standard (d : S.AntiVia U σ) : S.IsStandard := by
  by_cases h : σ*σ=1
  · have hc : Fintype.card (Fin 4) ≤ Fintype.card (fixed σ) := by
      rw [Fintype.card_coe, Fintype.card_fin, d.four h]
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let b : Fin 4 → Label := fun i => (e i).val
    have fix (i : Fin 4) : σ (b i) = b i := (Finset.mem_filter.mp (e i).property).2
    refine (S.standard_iff_real).mpr ⟨b,Subtype.val_injective.comp e.injective,?_⟩
    intro i j
    have eq := d.triples (b 0) (b i) (b j)
    rw [fix, fix, fix, Complex.star_def] at eq
    exact Complex.conj_eq_iff_im.mp eq
  · exact S.standard_of_symmetry _ ⟨_,d.square⟩ h

theorem standard_iff_anti (S : SIC) :
    S.IsStandard ↔ ∃ U : Mat, ∃ σ : Equiv.Perm Label, S.AntiVia U σ := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨r,hr⟩ := standard_conjugate
    have a : Sic4.standard.AntiVia 1 r := ⟨by simp, by simpa using hr⟩
    let τ : Equiv.Perm Label := p⁻¹ * r * p
    have hg : ∃ U : Mat, S.AntiVia U τ := by
      apply (S.anti_iff_triple τ 0).mpr
      intro i j
      have eq := fun k => (S.equivalentVia_iff_triple Sic4.standard p k).mp hp
      rw [eq 0, a.triples, eq (τ 0)]
      simp [τ]
    obtain ⟨V,hV⟩ := hg
    exact ⟨V,τ,hV⟩
  · rintro ⟨V,p,h⟩
    exact h.standard

end Sic4.SIC
