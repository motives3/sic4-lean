import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4614 : Holds checkMinor 4614 4616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4616 : Holds checkMinor 4616 4618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4618 : Holds checkMinor 4618 4620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4620 : Holds checkMinor 4620 4622 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4622 : Holds checkMinor 4622 4624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4624 : Holds checkMinor 4624 4626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4626 : Holds checkMinor 4626 4628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4628 : Holds checkMinor 4628 4630 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4630 : Holds checkMinor 4630 4632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4632 : Holds checkMinor 4632 4634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4634 : Holds checkMinor 4634 4636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4636 : Holds checkMinor 4636 4638 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4638 : Holds checkMinor 4638 4640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4640 : Holds checkMinor 4640 4642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4642 : Holds checkMinor 4642 4644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4644 : Holds checkMinor 4644 4646 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4614 : Holds checkMinor 4614 4646 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4614 sectionMinor4616) (Holds.concat sectionMinor4618 sectionMinor4620)) (Holds.concat (Holds.concat sectionMinor4622 sectionMinor4624) (Holds.concat sectionMinor4626 sectionMinor4628))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4630 sectionMinor4632) (Holds.concat sectionMinor4634 sectionMinor4636)) (Holds.concat (Holds.concat sectionMinor4638 sectionMinor4640) (Holds.concat sectionMinor4642 sectionMinor4644))))

end Sic4.Anchor.Replay.Roots
