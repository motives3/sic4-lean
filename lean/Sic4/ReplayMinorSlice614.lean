import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor614 : Holds checkMinor 614 616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor616 : Holds checkMinor 616 618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor618 : Holds checkMinor 618 620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor620 : Holds checkMinor 620 622 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor622 : Holds checkMinor 622 624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor624 : Holds checkMinor 624 626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor626 : Holds checkMinor 626 628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor628 : Holds checkMinor 628 630 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor630 : Holds checkMinor 630 632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor632 : Holds checkMinor 632 634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor634 : Holds checkMinor 634 636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor636 : Holds checkMinor 636 638 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor638 : Holds checkMinor 638 640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor640 : Holds checkMinor 640 642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor642 : Holds checkMinor 642 644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor644 : Holds checkMinor 644 646 :=
  Span.holds (by decide +kernel)

theorem rangeMinor614 : Holds checkMinor 614 646 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor614 sectionMinor616) (Holds.concat sectionMinor618 sectionMinor620)) (Holds.concat (Holds.concat sectionMinor622 sectionMinor624) (Holds.concat sectionMinor626 sectionMinor628))) (Holds.concat (Holds.concat (Holds.concat sectionMinor630 sectionMinor632) (Holds.concat sectionMinor634 sectionMinor636)) (Holds.concat (Holds.concat sectionMinor638 sectionMinor640) (Holds.concat sectionMinor642 sectionMinor644))))

end Sic4.Anchor.Replay.Roots
