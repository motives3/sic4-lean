import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4582 : Holds checkMinor 4582 4584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4584 : Holds checkMinor 4584 4586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4586 : Holds checkMinor 4586 4588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4588 : Holds checkMinor 4588 4590 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4590 : Holds checkMinor 4590 4592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4592 : Holds checkMinor 4592 4594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4594 : Holds checkMinor 4594 4596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4596 : Holds checkMinor 4596 4598 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4598 : Holds checkMinor 4598 4600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4600 : Holds checkMinor 4600 4602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4602 : Holds checkMinor 4602 4604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4604 : Holds checkMinor 4604 4606 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4606 : Holds checkMinor 4606 4608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4608 : Holds checkMinor 4608 4610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4610 : Holds checkMinor 4610 4612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4612 : Holds checkMinor 4612 4614 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4582 : Holds checkMinor 4582 4614 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4582 sectionMinor4584) (Holds.concat sectionMinor4586 sectionMinor4588)) (Holds.concat (Holds.concat sectionMinor4590 sectionMinor4592) (Holds.concat sectionMinor4594 sectionMinor4596))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4598 sectionMinor4600) (Holds.concat sectionMinor4602 sectionMinor4604)) (Holds.concat (Holds.concat sectionMinor4606 sectionMinor4608) (Holds.concat sectionMinor4610 sectionMinor4612))))

end Sic4.Anchor.Replay.Roots
