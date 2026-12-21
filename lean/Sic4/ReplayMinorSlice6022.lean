import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6022 : Holds checkMinor 6022 6024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6024 : Holds checkMinor 6024 6026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6026 : Holds checkMinor 6026 6028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6028 : Holds checkMinor 6028 6030 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6030 : Holds checkMinor 6030 6032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6032 : Holds checkMinor 6032 6034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6034 : Holds checkMinor 6034 6036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6036 : Holds checkMinor 6036 6038 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6038 : Holds checkMinor 6038 6040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6040 : Holds checkMinor 6040 6042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6042 : Holds checkMinor 6042 6044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6044 : Holds checkMinor 6044 6046 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6046 : Holds checkMinor 6046 6048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6048 : Holds checkMinor 6048 6050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6050 : Holds checkMinor 6050 6052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6052 : Holds checkMinor 6052 6054 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6022 : Holds checkMinor 6022 6054 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6022 sectionMinor6024) (Holds.concat sectionMinor6026 sectionMinor6028)) (Holds.concat (Holds.concat sectionMinor6030 sectionMinor6032) (Holds.concat sectionMinor6034 sectionMinor6036))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6038 sectionMinor6040) (Holds.concat sectionMinor6042 sectionMinor6044)) (Holds.concat (Holds.concat sectionMinor6046 sectionMinor6048) (Holds.concat sectionMinor6050 sectionMinor6052))))

end Sic4.Anchor.Replay.Roots
