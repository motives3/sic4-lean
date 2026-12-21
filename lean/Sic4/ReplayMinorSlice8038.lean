import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor8038 : Holds checkMinor 8038 8040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8040 : Holds checkMinor 8040 8042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8042 : Holds checkMinor 8042 8044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8044 : Holds checkMinor 8044 8046 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8046 : Holds checkMinor 8046 8048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8048 : Holds checkMinor 8048 8050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8050 : Holds checkMinor 8050 8052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8052 : Holds checkMinor 8052 8054 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8054 : Holds checkMinor 8054 8056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8056 : Holds checkMinor 8056 8058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8058 : Holds checkMinor 8058 8060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8060 : Holds checkMinor 8060 8062 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8062 : Holds checkMinor 8062 8064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8064 : Holds checkMinor 8064 8066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8066 : Holds checkMinor 8066 8068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8068 : Holds checkMinor 8068 8070 :=
  Span.holds (by decide +kernel)

theorem rangeMinor8038 : Holds checkMinor 8038 8070 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor8038 sectionMinor8040) (Holds.concat sectionMinor8042 sectionMinor8044)) (Holds.concat (Holds.concat sectionMinor8046 sectionMinor8048) (Holds.concat sectionMinor8050 sectionMinor8052))) (Holds.concat (Holds.concat (Holds.concat sectionMinor8054 sectionMinor8056) (Holds.concat sectionMinor8058 sectionMinor8060)) (Holds.concat (Holds.concat sectionMinor8062 sectionMinor8064) (Holds.concat sectionMinor8066 sectionMinor8068))))

end Sic4.Anchor.Replay.Roots
