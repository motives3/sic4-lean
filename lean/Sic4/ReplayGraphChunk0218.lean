import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 225601 through 226624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval225600 : Range fixed 225600 128 := verified_hot (by decide +kernel)
private theorem interval225728 : Range fixed 225728 128 := verified_hot (by decide +kernel)
private theorem interval225856 : Range fixed 225856 128 := verified_hot (by decide +kernel)
private theorem interval225984 : Range fixed 225984 128 := verified_hot (by decide +kernel)
private theorem interval226112 : Range fixed 226112 128 := verified_hot (by decide +kernel)
private theorem interval226240 : Range fixed 226240 128 := verified_hot (by decide +kernel)
private theorem interval226368 : Range fixed 226368 128 := verified_hot (by decide +kernel)
private theorem interval226496 : Range fixed 226496 128 := verified_hot (by decide +kernel)

theorem page218 : Range fixed 225600 1024 :=
  (((interval225600.append interval225728).append (interval225856.append interval225984)).append ((interval226112.append interval226240).append (interval226368.append interval226496)))

end Sic4.Anchor.Replay.GraphTrace
