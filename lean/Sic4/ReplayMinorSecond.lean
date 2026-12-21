import Sic4.ReplayMinorFirst

namespace Sic4.Anchor.Replay.Roots
open GraphTrace
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

theorem secondLength : (seedGraph 1).length + 5 ≤ 24 := by decide +kernel
theorem secondBalance : Graph.Balanced (seedGraph 1 ++ Graph.columnMinor (endpoints 1 21)
    (endpoints 1 36) 1) := by decide +kernel
#time theorem secondSigns : signedTest GraphTrace.fixed 1 1 = true := by decide +kernel
#time theorem secondLinks : ∀ i, aligned GraphTrace.fixed 1 i := by decide +kernel
theorem second : startCheck GraphTrace.fixed 1 := by
  rw [startCheck,show Records.position 1 = 2 by decide +kernel, if_neg (by decide)]
  exact ⟨secondLength,secondBalance,secondLinks,secondSigns⟩

end Sic4.Anchor.Replay.Roots
