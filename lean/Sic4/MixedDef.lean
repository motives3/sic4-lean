import Sic4.QuartetDef

noncomputable section
namespace Sic4.SIC

/-- A real quartet in which exactly the first pair has negative overlap. -/
def MixedQuartet (S : SIC) : Prop :=
  ∃ b : Fin 4 → Label, Function.Injective b ∧
    ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) =
      if i < 2 ∧ j < 2 then -(Real.sqrt 5 : ℂ)/5 else (Real.sqrt 5 : ℂ)/5

end Sic4.SIC
