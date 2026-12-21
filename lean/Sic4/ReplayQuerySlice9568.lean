import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery9568 : Holds checkQuery 9568 9584 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9584 : Holds checkQuery 9584 9600 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9600 : Holds checkQuery 9600 9616 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9616 : Holds checkQuery 9616 9632 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9632 : Holds checkQuery 9632 9648 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9648 : Holds checkQuery 9648 9664 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9664 : Holds checkQuery 9664 9680 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9680 : Holds checkQuery 9680 9696 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9696 : Holds checkQuery 9696 9712 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9712 : Holds checkQuery 9712 9728 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9728 : Holds checkQuery 9728 9744 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9744 : Holds checkQuery 9744 9760 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9760 : Holds checkQuery 9760 9776 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9776 : Holds checkQuery 9776 9792 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9792 : Holds checkQuery 9792 9808 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9808 : Holds checkQuery 9808 9824 :=
  Span.holds (by decide +kernel)

theorem rangeQuery9568 : Holds checkQuery 9568 9824 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery9568 sectionQuery9584) (Holds.concat sectionQuery9600 sectionQuery9616)) (Holds.concat (Holds.concat sectionQuery9632 sectionQuery9648) (Holds.concat sectionQuery9664 sectionQuery9680))) (Holds.concat (Holds.concat (Holds.concat sectionQuery9696 sectionQuery9712) (Holds.concat sectionQuery9728 sectionQuery9744)) (Holds.concat (Holds.concat sectionQuery9760 sectionQuery9776) (Holds.concat sectionQuery9792 sectionQuery9808))))

end Sic4.Anchor.Replay.Roots
