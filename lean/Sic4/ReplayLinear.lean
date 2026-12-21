import Sic4.ReplayLinearProof
import Sic4.ReplayLinearBank
import Sic4.ReplayLinearQueries

/-!
# Checked elimination of the anchored diagram queries

All determinant inputs and all query outputs use the original graph
numbering. The same 539 real parameters work for every query.
-/
namespace Sic4.Anchor.Replay.Linear
open Elim Data
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem reduce (x : ℕ → ℝ) (hz : ∀ i : Fin 8194, value x (start i.val) = 0) :
    ∃ w : Fin 539 → ℝ, ∀ k : Fin 11792,
      Real.sqrt (Data.decode (rowNumber k.val)).rad * value x (raw k.val) =
        (Data.decode (rowNumber k.val)).eval w :=
  reduce_of_checks x hz checkedBank checkedQueries

theorem reduceRows (x : ℕ → ℝ) (hz : ∀ i : Fin 8194, value x (start i.val) = 0)
    (hq : ∀ b i j, request b i j < 11792) :
    ∃ w : Fin 539 → ℝ, ∀ b i j,
      Real.sqrt (rationalRows b i j).rad * value x (raw (request b i j)) =
        (rationalRows b i j).eval w := by
  obtain ⟨w, hw⟩ := reduce x hz
  exact ⟨w, fun b i j => hw ⟨request b i j, hq b i j⟩⟩

end Sic4.Anchor.Replay.Linear
