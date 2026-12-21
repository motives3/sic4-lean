import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5542 : Holds checkMinor 5542 5544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5544 : Holds checkMinor 5544 5546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5546 : Holds checkMinor 5546 5548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5548 : Holds checkMinor 5548 5550 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5550 : Holds checkMinor 5550 5552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5552 : Holds checkMinor 5552 5554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5554 : Holds checkMinor 5554 5556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5556 : Holds checkMinor 5556 5558 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5558 : Holds checkMinor 5558 5560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5560 : Holds checkMinor 5560 5562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5562 : Holds checkMinor 5562 5564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5564 : Holds checkMinor 5564 5566 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5566 : Holds checkMinor 5566 5568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5568 : Holds checkMinor 5568 5570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5570 : Holds checkMinor 5570 5572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5572 : Holds checkMinor 5572 5574 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5542 : Holds checkMinor 5542 5574 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5542 sectionMinor5544) (Holds.concat sectionMinor5546 sectionMinor5548)) (Holds.concat (Holds.concat sectionMinor5550 sectionMinor5552) (Holds.concat sectionMinor5554 sectionMinor5556))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5558 sectionMinor5560) (Holds.concat sectionMinor5562 sectionMinor5564)) (Holds.concat (Holds.concat sectionMinor5566 sectionMinor5568) (Holds.concat sectionMinor5570 sectionMinor5572))))

end Sic4.Anchor.Replay.Roots
