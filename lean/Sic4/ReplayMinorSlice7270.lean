import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7270 : Holds checkMinor 7270 7272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7272 : Holds checkMinor 7272 7274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7274 : Holds checkMinor 7274 7276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7276 : Holds checkMinor 7276 7278 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7278 : Holds checkMinor 7278 7280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7280 : Holds checkMinor 7280 7282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7282 : Holds checkMinor 7282 7284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7284 : Holds checkMinor 7284 7286 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7286 : Holds checkMinor 7286 7288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7288 : Holds checkMinor 7288 7290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7290 : Holds checkMinor 7290 7292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7292 : Holds checkMinor 7292 7294 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7294 : Holds checkMinor 7294 7296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7296 : Holds checkMinor 7296 7298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7298 : Holds checkMinor 7298 7300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7300 : Holds checkMinor 7300 7302 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7270 : Holds checkMinor 7270 7302 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7270 sectionMinor7272) (Holds.concat sectionMinor7274 sectionMinor7276)) (Holds.concat (Holds.concat sectionMinor7278 sectionMinor7280) (Holds.concat sectionMinor7282 sectionMinor7284))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7286 sectionMinor7288) (Holds.concat sectionMinor7290 sectionMinor7292)) (Holds.concat (Holds.concat sectionMinor7294 sectionMinor7296) (Holds.concat sectionMinor7298 sectionMinor7300))))

end Sic4.Anchor.Replay.Roots
