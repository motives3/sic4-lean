import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7046 : Holds checkMinor 7046 7048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7048 : Holds checkMinor 7048 7050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7050 : Holds checkMinor 7050 7052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7052 : Holds checkMinor 7052 7054 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7054 : Holds checkMinor 7054 7056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7056 : Holds checkMinor 7056 7058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7058 : Holds checkMinor 7058 7060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7060 : Holds checkMinor 7060 7062 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7062 : Holds checkMinor 7062 7064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7064 : Holds checkMinor 7064 7066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7066 : Holds checkMinor 7066 7068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7068 : Holds checkMinor 7068 7070 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7070 : Holds checkMinor 7070 7072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7072 : Holds checkMinor 7072 7074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7074 : Holds checkMinor 7074 7076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7076 : Holds checkMinor 7076 7078 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7046 : Holds checkMinor 7046 7078 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7046 sectionMinor7048) (Holds.concat sectionMinor7050 sectionMinor7052)) (Holds.concat (Holds.concat sectionMinor7054 sectionMinor7056) (Holds.concat sectionMinor7058 sectionMinor7060))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7062 sectionMinor7064) (Holds.concat sectionMinor7066 sectionMinor7068)) (Holds.concat (Holds.concat sectionMinor7070 sectionMinor7072) (Holds.concat sectionMinor7074 sectionMinor7076))))

end Sic4.Anchor.Replay.Roots
