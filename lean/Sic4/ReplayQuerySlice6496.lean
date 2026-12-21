import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery6496 : Holds checkQuery 6496 6512 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6512 : Holds checkQuery 6512 6528 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6528 : Holds checkQuery 6528 6544 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6544 : Holds checkQuery 6544 6560 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6560 : Holds checkQuery 6560 6576 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6576 : Holds checkQuery 6576 6592 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6592 : Holds checkQuery 6592 6608 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6608 : Holds checkQuery 6608 6624 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6624 : Holds checkQuery 6624 6640 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6640 : Holds checkQuery 6640 6656 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6656 : Holds checkQuery 6656 6672 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6672 : Holds checkQuery 6672 6688 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6688 : Holds checkQuery 6688 6704 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6704 : Holds checkQuery 6704 6720 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6720 : Holds checkQuery 6720 6736 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6736 : Holds checkQuery 6736 6752 :=
  Span.holds (by decide +kernel)

theorem rangeQuery6496 : Holds checkQuery 6496 6752 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery6496 sectionQuery6512) (Holds.concat sectionQuery6528 sectionQuery6544)) (Holds.concat (Holds.concat sectionQuery6560 sectionQuery6576) (Holds.concat sectionQuery6592 sectionQuery6608))) (Holds.concat (Holds.concat (Holds.concat sectionQuery6624 sectionQuery6640) (Holds.concat sectionQuery6656 sectionQuery6672)) (Holds.concat (Holds.concat sectionQuery6688 sectionQuery6704) (Holds.concat sectionQuery6720 sectionQuery6736))))

end Sic4.Anchor.Replay.Roots
