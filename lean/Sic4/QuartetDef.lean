import Sic4.Triple
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace Sic4.SIC

/-- Four labels already in a gauge with positive real Gram entries. -/
def PositiveQuartet (S : SIC) : Prop :=
  ∃ b : Fin 4 → Label, Function.Injective b ∧
    ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) = (Real.sqrt 5 : ℂ)/5

end Sic4.SIC
