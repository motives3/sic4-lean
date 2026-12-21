import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4518 : Holds checkMinor 4518 4520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4520 : Holds checkMinor 4520 4522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4522 : Holds checkMinor 4522 4524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4524 : Holds checkMinor 4524 4526 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4526 : Holds checkMinor 4526 4528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4528 : Holds checkMinor 4528 4530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4530 : Holds checkMinor 4530 4532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4532 : Holds checkMinor 4532 4534 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4534 : Holds checkMinor 4534 4536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4536 : Holds checkMinor 4536 4538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4538 : Holds checkMinor 4538 4540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4540 : Holds checkMinor 4540 4542 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4542 : Holds checkMinor 4542 4544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4544 : Holds checkMinor 4544 4546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4546 : Holds checkMinor 4546 4548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4548 : Holds checkMinor 4548 4550 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4518 : Holds checkMinor 4518 4550 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4518 sectionMinor4520) (Holds.concat sectionMinor4522 sectionMinor4524)) (Holds.concat (Holds.concat sectionMinor4526 sectionMinor4528) (Holds.concat sectionMinor4530 sectionMinor4532))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4534 sectionMinor4536) (Holds.concat sectionMinor4538 sectionMinor4540)) (Holds.concat (Holds.concat sectionMinor4542 sectionMinor4544) (Holds.concat sectionMinor4546 sectionMinor4548))))

end Sic4.Anchor.Replay.Roots
