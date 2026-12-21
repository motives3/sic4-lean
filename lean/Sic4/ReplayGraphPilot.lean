import Sic4.ReplayGraphParts

/-! Continuation of the graph proof in four consecutive intervals. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

#time private theorem r1344 : Range fixed 1344 256 := verified_cached (by decide +kernel)
#time private theorem r1600 : Range fixed 1600 256 := verified_cached (by decide +kernel)
#time private theorem r1856 : Range fixed 1856 256 := verified_cached (by decide +kernel)
#time private theorem r2112 : Range fixed 2112 256 := verified_cached (by decide +kernel)

theorem ready2368 : Ready fixed 2368 :=
  ready1344.append ((r1344.append r1600).append (r1856.append r2112))

end Sic4.Anchor.Replay.GraphTrace
