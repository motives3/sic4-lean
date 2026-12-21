import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5702 : Holds checkMinor 5702 5704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5704 : Holds checkMinor 5704 5706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5706 : Holds checkMinor 5706 5708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5708 : Holds checkMinor 5708 5710 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5710 : Holds checkMinor 5710 5712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5712 : Holds checkMinor 5712 5714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5714 : Holds checkMinor 5714 5716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5716 : Holds checkMinor 5716 5718 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5718 : Holds checkMinor 5718 5720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5720 : Holds checkMinor 5720 5722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5722 : Holds checkMinor 5722 5724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5724 : Holds checkMinor 5724 5726 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5726 : Holds checkMinor 5726 5728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5728 : Holds checkMinor 5728 5730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5730 : Holds checkMinor 5730 5732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5732 : Holds checkMinor 5732 5734 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5702 : Holds checkMinor 5702 5734 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5702 sectionMinor5704) (Holds.concat sectionMinor5706 sectionMinor5708)) (Holds.concat (Holds.concat sectionMinor5710 sectionMinor5712) (Holds.concat sectionMinor5714 sectionMinor5716))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5718 sectionMinor5720) (Holds.concat sectionMinor5722 sectionMinor5724)) (Holds.concat (Holds.concat sectionMinor5726 sectionMinor5728) (Holds.concat sectionMinor5730 sectionMinor5732))))

end Sic4.Anchor.Replay.Roots
