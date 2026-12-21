import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6534 : Holds checkMinor 6534 6536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6536 : Holds checkMinor 6536 6538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6538 : Holds checkMinor 6538 6540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6540 : Holds checkMinor 6540 6542 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6542 : Holds checkMinor 6542 6544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6544 : Holds checkMinor 6544 6546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6546 : Holds checkMinor 6546 6548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6548 : Holds checkMinor 6548 6550 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6550 : Holds checkMinor 6550 6552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6552 : Holds checkMinor 6552 6554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6554 : Holds checkMinor 6554 6556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6556 : Holds checkMinor 6556 6558 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6558 : Holds checkMinor 6558 6560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6560 : Holds checkMinor 6560 6562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6562 : Holds checkMinor 6562 6564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6564 : Holds checkMinor 6564 6566 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6534 : Holds checkMinor 6534 6566 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6534 sectionMinor6536) (Holds.concat sectionMinor6538 sectionMinor6540)) (Holds.concat (Holds.concat sectionMinor6542 sectionMinor6544) (Holds.concat sectionMinor6546 sectionMinor6548))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6550 sectionMinor6552) (Holds.concat sectionMinor6554 sectionMinor6556)) (Holds.concat (Holds.concat sectionMinor6558 sectionMinor6560) (Holds.concat sectionMinor6562 sectionMinor6564))))

end Sic4.Anchor.Replay.Roots
