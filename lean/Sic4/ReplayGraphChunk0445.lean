import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 458049 through 459072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval458048 : Range fixed 458048 128 := verified_hot (by decide +kernel)
private theorem interval458176 : Range fixed 458176 128 := verified_hot (by decide +kernel)
private theorem interval458304 : Range fixed 458304 128 := verified_hot (by decide +kernel)
private theorem interval458432 : Range fixed 458432 128 := verified_hot (by decide +kernel)
private theorem interval458560 : Range fixed 458560 128 := verified_hot (by decide +kernel)
private theorem interval458688 : Range fixed 458688 128 := verified_hot (by decide +kernel)
private theorem interval458816 : Range fixed 458816 128 := verified_hot (by decide +kernel)
private theorem interval458944 : Range fixed 458944 128 := verified_hot (by decide +kernel)

theorem page445 : Range fixed 458048 1024 :=
  (((interval458048.append interval458176).append (interval458304.append interval458432)).append ((interval458560.append interval458688).append (interval458816.append interval458944)))

end Sic4.Anchor.Replay.GraphTrace
