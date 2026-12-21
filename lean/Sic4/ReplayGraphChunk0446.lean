import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 459073 through 460096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval459072 : Range fixed 459072 128 := verified_hot (by decide +kernel)
private theorem interval459200 : Range fixed 459200 128 := verified_hot (by decide +kernel)
private theorem interval459328 : Range fixed 459328 128 := verified_hot (by decide +kernel)
private theorem interval459456 : Range fixed 459456 128 := verified_hot (by decide +kernel)
private theorem interval459584 : Range fixed 459584 128 := verified_hot (by decide +kernel)
private theorem interval459712 : Range fixed 459712 128 := verified_hot (by decide +kernel)
private theorem interval459840 : Range fixed 459840 128 := verified_hot (by decide +kernel)
private theorem interval459968 : Range fixed 459968 128 := verified_hot (by decide +kernel)

theorem page446 : Range fixed 459072 1024 :=
  (((interval459072.append interval459200).append (interval459328.append interval459456)).append ((interval459584.append interval459712).append (interval459840.append interval459968)))

end Sic4.Anchor.Replay.GraphTrace
