import Sic4.ReplayFive
import Sic4.ReplayGraphFixed

namespace Sic4.Anchor.Replay.Roots
open GraphTrace
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def testQuery (j : ℕ) : Prop :=
  if h : j < 11792 then five GraphTrace.fixed ⟨j,h⟩ else True

instance (j) : Decidable (testQuery j) := by unfold testQuery; infer_instance

theorem firstQueries : ∀ j : Fin 32, testQuery j.val := by decide +kernel

end Sic4.Anchor.Replay.Roots
