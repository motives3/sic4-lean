import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor518 : Holds checkMinor 518 520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor520 : Holds checkMinor 520 522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor522 : Holds checkMinor 522 524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor524 : Holds checkMinor 524 526 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor526 : Holds checkMinor 526 528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor528 : Holds checkMinor 528 530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor530 : Holds checkMinor 530 532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor532 : Holds checkMinor 532 534 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor534 : Holds checkMinor 534 536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor536 : Holds checkMinor 536 538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor538 : Holds checkMinor 538 540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor540 : Holds checkMinor 540 542 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor542 : Holds checkMinor 542 544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor544 : Holds checkMinor 544 546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor546 : Holds checkMinor 546 548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor548 : Holds checkMinor 548 550 :=
  Span.holds (by decide +kernel)

theorem rangeMinor518 : Holds checkMinor 518 550 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor518 sectionMinor520) (Holds.concat sectionMinor522 sectionMinor524)) (Holds.concat (Holds.concat sectionMinor526 sectionMinor528) (Holds.concat sectionMinor530 sectionMinor532))) (Holds.concat (Holds.concat (Holds.concat sectionMinor534 sectionMinor536) (Holds.concat sectionMinor538 sectionMinor540)) (Holds.concat (Holds.concat sectionMinor542 sectionMinor544) (Holds.concat sectionMinor546 sectionMinor548))))

end Sic4.Anchor.Replay.Roots
