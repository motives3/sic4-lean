import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 281921 through 282944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval281920 : Range fixed 281920 128 := verified_hot (by decide +kernel)
private theorem interval282048 : Range fixed 282048 128 := verified_hot (by decide +kernel)
private theorem interval282176 : Range fixed 282176 128 := verified_hot (by decide +kernel)
private theorem interval282304 : Range fixed 282304 128 := verified_hot (by decide +kernel)
private theorem interval282432 : Range fixed 282432 128 := verified_hot (by decide +kernel)
private theorem interval282560 : Range fixed 282560 128 := verified_hot (by decide +kernel)
private theorem interval282688 : Range fixed 282688 128 := verified_hot (by decide +kernel)
private theorem interval282816 : Range fixed 282816 128 := verified_hot (by decide +kernel)

theorem page273 : Range fixed 281920 1024 :=
  (((interval281920.append interval282048).append (interval282176.append interval282304)).append ((interval282432.append interval282560).append (interval282688.append interval282816)))

end Sic4.Anchor.Replay.GraphTrace
