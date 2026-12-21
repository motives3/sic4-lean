import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7526 : Holds checkMinor 7526 7528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7528 : Holds checkMinor 7528 7530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7530 : Holds checkMinor 7530 7532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7532 : Holds checkMinor 7532 7534 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7534 : Holds checkMinor 7534 7536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7536 : Holds checkMinor 7536 7538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7538 : Holds checkMinor 7538 7540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7540 : Holds checkMinor 7540 7542 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7542 : Holds checkMinor 7542 7544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7544 : Holds checkMinor 7544 7546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7546 : Holds checkMinor 7546 7548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7548 : Holds checkMinor 7548 7550 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7550 : Holds checkMinor 7550 7552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7552 : Holds checkMinor 7552 7554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7554 : Holds checkMinor 7554 7556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7556 : Holds checkMinor 7556 7558 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7526 : Holds checkMinor 7526 7558 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7526 sectionMinor7528) (Holds.concat sectionMinor7530 sectionMinor7532)) (Holds.concat (Holds.concat sectionMinor7534 sectionMinor7536) (Holds.concat sectionMinor7538 sectionMinor7540))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7542 sectionMinor7544) (Holds.concat sectionMinor7546 sectionMinor7548)) (Holds.concat (Holds.concat sectionMinor7550 sectionMinor7552) (Holds.concat sectionMinor7554 sectionMinor7556))))

end Sic4.Anchor.Replay.Roots
