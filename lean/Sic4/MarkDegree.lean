import Sic4.SquareDegree
import Sic4.EdgeGenerators

/-! Uniform field degree bounds for four-dimensional complex SICs. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

variable (S : SIC)

/-- All oriented triples over the squares of the triples through a. -/
def markExtension (a : Label) : IntermediateField (S.squaredMark a) ℂ :=
  S.orientedField.toIntermediateField (fun x => S.squaredMark_le a x.property)

theorem Generates.degree {S : SIC} {a : Label} {B : Finset ℂ} (h : S.Generates a B) :
    Module.Finite (S.squaredMark a) (S.markExtension a) ∧
    Module.finrank (S.squaredMark a) (S.markExtension a) ≤ 2 ^ B.card := by
  obtain ⟨K,mem,fin,bound⟩ := square_degree (S.squaredMark a) B (by
    intro z hz
    obtain ⟨i,j,rfl⟩ := h.1 z hz
    exact S.mem_squaredMark a i j)
  have incl : S.markExtension a ≤ K := h.2 K.toSubfield (fun z hz =>
    K.algebraMap_mem ⟨z,hz⟩) mem
  let f := IntermediateField.inclusion incl
  haveI : Module.Finite (S.squaredMark a) K := fin
  exact ⟨Module.Finite.of_injective f.toLinearMap f.injective,
    (IntermediateField.finrank_le_of_le_right incl).trans bound⟩

/-- This bound uses neither four-column independence nor a good edge. -/
theorem square_index (a : Label) :
    Module.Finite (S.squaredMark a) (S.markExtension a) ∧
    Module.finrank (S.squaredMark a) (S.markExtension a) ≤ 128 := by
  obtain ⟨B,h,b⟩ := S.seven_generators a
  exact ⟨h.degree.1,h.degree.2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) b)⟩

theorem FullSpark4.square_index {S : SIC} (fs : S.FullSpark4) (a : Label) :
    Module.finrank (S.squaredMark a) (S.markExtension a) ≤ 16 := by
  let b : Label := if a = 0 then 1 else 0
  have ab : a ≠ b := by unfold b; split <;> simp_all
  obtain ⟨B,_,h,n⟩ := fs.four_generators ab
  exact h.degree.2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (card_image_le.trans n))

end Sic4.SIC
