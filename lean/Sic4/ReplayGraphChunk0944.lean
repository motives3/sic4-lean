import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 969025 through 970048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval969024 : Range fixed 969024 128 := verified_hot (by decide +kernel)
private theorem interval969152 : Range fixed 969152 128 := verified_hot (by decide +kernel)
private theorem interval969280 : Range fixed 969280 128 := verified_hot (by decide +kernel)
private theorem interval969408 : Range fixed 969408 128 := verified_hot (by decide +kernel)
private theorem interval969536 : Range fixed 969536 128 := verified_hot (by decide +kernel)
private theorem interval969664 : Range fixed 969664 128 := verified_hot (by decide +kernel)
private theorem interval969792 : Range fixed 969792 128 := verified_hot (by decide +kernel)
private theorem interval969920 : Range fixed 969920 128 := verified_hot (by decide +kernel)

theorem page944 : Range fixed 969024 1024 :=
  (((interval969024.append interval969152).append (interval969280.append interval969408)).append ((interval969536.append interval969664).append (interval969792.append interval969920)))

end Sic4.Anchor.Replay.GraphTrace
