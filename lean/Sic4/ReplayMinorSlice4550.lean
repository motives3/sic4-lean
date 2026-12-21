import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4550 : Holds checkMinor 4550 4552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4552 : Holds checkMinor 4552 4554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4554 : Holds checkMinor 4554 4556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4556 : Holds checkMinor 4556 4558 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4558 : Holds checkMinor 4558 4560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4560 : Holds checkMinor 4560 4562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4562 : Holds checkMinor 4562 4564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4564 : Holds checkMinor 4564 4566 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4566 : Holds checkMinor 4566 4568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4568 : Holds checkMinor 4568 4570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4570 : Holds checkMinor 4570 4572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4572 : Holds checkMinor 4572 4574 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4574 : Holds checkMinor 4574 4576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4576 : Holds checkMinor 4576 4578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4578 : Holds checkMinor 4578 4580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4580 : Holds checkMinor 4580 4582 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4550 : Holds checkMinor 4550 4582 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4550 sectionMinor4552) (Holds.concat sectionMinor4554 sectionMinor4556)) (Holds.concat (Holds.concat sectionMinor4558 sectionMinor4560) (Holds.concat sectionMinor4562 sectionMinor4564))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4566 sectionMinor4568) (Holds.concat sectionMinor4570 sectionMinor4572)) (Holds.concat (Holds.concat sectionMinor4574 sectionMinor4576) (Holds.concat sectionMinor4578 sectionMinor4580))))

end Sic4.Anchor.Replay.Roots
