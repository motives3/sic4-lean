import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 918849 through 919872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval918848 : Range fixed 918848 128 := verified_hot (by decide +kernel)
private theorem interval918976 : Range fixed 918976 128 := verified_hot (by decide +kernel)
private theorem interval919104 : Range fixed 919104 128 := verified_hot (by decide +kernel)
private theorem interval919232 : Range fixed 919232 128 := verified_hot (by decide +kernel)
private theorem interval919360 : Range fixed 919360 128 := verified_hot (by decide +kernel)
private theorem interval919488 : Range fixed 919488 128 := verified_hot (by decide +kernel)
private theorem interval919616 : Range fixed 919616 128 := verified_hot (by decide +kernel)
private theorem interval919744 : Range fixed 919744 128 := verified_hot (by decide +kernel)

theorem page895 : Range fixed 918848 1024 :=
  (((interval918848.append interval918976).append (interval919104.append interval919232)).append ((interval919360.append interval919488).append (interval919616.append interval919744)))

end Sic4.Anchor.Replay.GraphTrace
