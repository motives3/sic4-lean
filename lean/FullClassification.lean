import Sic4.ReplayFrontier
import Sic4.ReplayGraphAll
import Sic4.ReplayQueryRanges
import Sic4.ReplayMinorRanges
import JoinMeasures
import Targets

/-! No assumptions on reduction data are carried into the theorem about lines. -/
namespace Sic4.Anchor.Replay
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem completed : Pending where
  nodes j hj hj' := GraphTrace.all_nodes j (by omega) (by omega)
  minors := Roots.checkedMinor
  queries j hj hj' := Roots.checkedQuery j (by omega) hj'
  columns := Measure.assembled

theorem classification (S : SIC) : S.IsStandard :=
  completed.standard S

end Sic4.Anchor.Replay

namespace Sic4.Working
open Matrix
open scoped Matrix

theorem unrestricted : Unrestricted :=
  of_classification Anchor.Replay.classification

theorem sixteen_lines (v : Fin 16 → Fin 4 → ℂ) (c : ℝ)
    (unit : ∀ i, overlap (v i) (v i) = 1)
    (ang : ∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c)
    (dist : ∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) :
    c = 1/5 ∧ ∃ (σ : Equiv.Perm Label) (U : Mat), Uᴴ * U = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • standard.v (σ i) :=
  unrestricted v c unit ang dist

#print axioms Anchor.Replay.completed
#print axioms Anchor.Replay.classification
#print axioms unrestricted
#print axioms sixteen_lines
end Sic4.Working
