import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 936257 through 937280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval936256 : Range fixed 936256 128 := verified_hot (by decide +kernel)
private theorem interval936384 : Range fixed 936384 128 := verified_hot (by decide +kernel)
private theorem interval936512 : Range fixed 936512 128 := verified_hot (by decide +kernel)
private theorem interval936640 : Range fixed 936640 128 := verified_hot (by decide +kernel)
private theorem interval936768 : Range fixed 936768 128 := verified_hot (by decide +kernel)
private theorem interval936896 : Range fixed 936896 128 := verified_hot (by decide +kernel)
private theorem interval937024 : Range fixed 937024 128 := verified_hot (by decide +kernel)
private theorem interval937152 : Range fixed 937152 128 := verified_hot (by decide +kernel)

theorem page912 : Range fixed 936256 1024 :=
  (((interval936256.append interval936384).append (interval936512.append interval936640)).append ((interval936768.append interval936896).append (interval937024.append interval937152)))

end Sic4.Anchor.Replay.GraphTrace
