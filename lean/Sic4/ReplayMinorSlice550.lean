import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor550 : Holds checkMinor 550 552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor552 : Holds checkMinor 552 554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor554 : Holds checkMinor 554 556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor556 : Holds checkMinor 556 558 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor558 : Holds checkMinor 558 560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor560 : Holds checkMinor 560 562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor562 : Holds checkMinor 562 564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor564 : Holds checkMinor 564 566 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor566 : Holds checkMinor 566 568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor568 : Holds checkMinor 568 570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor570 : Holds checkMinor 570 572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor572 : Holds checkMinor 572 574 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor574 : Holds checkMinor 574 576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor576 : Holds checkMinor 576 578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor578 : Holds checkMinor 578 580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor580 : Holds checkMinor 580 582 :=
  Span.holds (by decide +kernel)

theorem rangeMinor550 : Holds checkMinor 550 582 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor550 sectionMinor552) (Holds.concat sectionMinor554 sectionMinor556)) (Holds.concat (Holds.concat sectionMinor558 sectionMinor560) (Holds.concat sectionMinor562 sectionMinor564))) (Holds.concat (Holds.concat (Holds.concat sectionMinor566 sectionMinor568) (Holds.concat sectionMinor570 sectionMinor572)) (Holds.concat (Holds.concat sectionMinor574 sectionMinor576) (Holds.concat sectionMinor578 sectionMinor580))))

end Sic4.Anchor.Replay.Roots
