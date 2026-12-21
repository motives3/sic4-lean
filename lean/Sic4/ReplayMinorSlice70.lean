import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor70 : Holds checkMinor 70 72 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor72 : Holds checkMinor 72 74 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor74 : Holds checkMinor 74 76 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor76 : Holds checkMinor 76 78 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor78 : Holds checkMinor 78 80 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor80 : Holds checkMinor 80 82 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor82 : Holds checkMinor 82 84 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor84 : Holds checkMinor 84 86 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor86 : Holds checkMinor 86 88 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor88 : Holds checkMinor 88 90 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor90 : Holds checkMinor 90 92 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor92 : Holds checkMinor 92 94 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor94 : Holds checkMinor 94 96 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor96 : Holds checkMinor 96 98 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor98 : Holds checkMinor 98 100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor100 : Holds checkMinor 100 102 :=
  Span.holds (by decide +kernel)

theorem rangeMinor70 : Holds checkMinor 70 102 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor70 sectionMinor72) (Holds.concat sectionMinor74 sectionMinor76)) (Holds.concat (Holds.concat sectionMinor78 sectionMinor80) (Holds.concat sectionMinor82 sectionMinor84))) (Holds.concat (Holds.concat (Holds.concat sectionMinor86 sectionMinor88) (Holds.concat sectionMinor90 sectionMinor92)) (Holds.concat (Holds.concat sectionMinor94 sectionMinor96) (Holds.concat sectionMinor98 sectionMinor100))))

end Sic4.Anchor.Replay.Roots
